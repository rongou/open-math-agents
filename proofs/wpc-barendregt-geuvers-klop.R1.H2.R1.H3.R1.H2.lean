import OMAReductions.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1
open OMA.S_wpc_barendregt_geuvers_klop
def H1 : Prop := ¬ (∃ (I : Type) (s : I -> I) (a d e : I -> Prop) (n : I) (q : Prop),
    (∀ i, a i -> a (s i)) /\ (∀ i, d i ↔ a (s i)) /\ (∀ i, a i -> d i -> e i) /\
    ((∀ i, d i -> e (s i)) -> q) /\ a n /\ (e n -> ¬ q))
def H2 : Prop := ∀ n (P : Specification (Fin n)), SystemWeaklyNormalizing P ->
  let V := Set (Fin n)
  let F := fun (i : V) => i.Nonempty /\ ∃ Γ t, ValidContext P Γ /\ Normal t /\ i = {s | HasType P Γ t (.sort s)}
  (∃ Γ, ValidContext P Γ /\ ∀ i, F i -> ∃ t e, Normal t /\ (∀ s ∈ i, HasType P Γ t (.sort s)) /\ HasType P Γ e t) ->
  let T := fun (i j k : V) => F i /\ F j /\ F k /\ k = {c | ∃ a ∈ i, ∃ b ∈ j, P.rule a b c}
  let E := fun (i k : V) (p : Bool) => if p then ∃ j, T i j k else (F i /\ F k /\ k ⊂ i) ∨ ∃ j, T j i k
  let Path := fun (e : V -> V -> Bool -> Prop) (i j : V) (b : Bool) =>
    ∀ R : V -> V -> Bool -> Prop, (∀ x, R x x false) -> (∀ x y z p q, e x y p -> R y z q -> R x z (p.xor q)) -> R i j b
  let Cmp := fun e (C : Set V) => ∃ r ∈ C, ∀ v, v ∈ C ↔ (∃ b, Path e r v b) /\ ∃ b, Path e v r b
  let A := fun s => {t | P.sortAxioms s t}
  let Pos := Relation.ReflTransGen (fun i j => E i j false)
  let L := fun (C : Set V) i => ∃ s, {s} ∈ C /\ (A s).Nonempty /\ Pos (A s) i
  let G := fun C i k (b : Bool) => L C i /\ L C k /\ (if b then ∃ j, L C j /\ T i j k else E i k false)
  let D := fun (C : Set V) i => L C i /\ ∃ j ∈ C, ∃ k ∈ C, T i j k
  (∃ C, Cmp E C /\ (∃ i ∈ C, Path E i i true) /\ (∃ i ∈ C, ∃ j ∈ C, ∃ k ∈ C, T i j k) /\
    ∃ U, Cmp (G C) U /\ (∀ i ∈ U, ∀ b, ∃ d, D C d /\ Path (G C) i d b) /\
    (∃ i ∈ U, ∃ k ∈ U, G C i k true) /\ ∃ i j k s, T i j k /\ j ∈ U /\ k ∈ U /\ {s} ∈ U /\ (A s).Nonempty /\ Pos (A s) i) ->
  ∃ (I : Type) (s : I -> I) (a d e : I -> Prop) (n : I) (q : Prop),
    (∀ i, a i -> a (s i)) /\ (∀ i, d i ↔ a (s i)) /\ (∀ i, a i -> d i -> e i) /\
    ((∀ i, d i -> e (s i)) -> q) /\ a n /\ (e n -> ¬ q)
theorem main : H1 -> H2 -> OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1.H2 := fun no realize n P hw witnesses cfg => no (realize n P hw witnesses cfg)
end OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1
theorem wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_case1Proof : OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1.H1 := by intro;aesop
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop
universe u
abbrev ProfileSet (S:Type u):=Set (Set S)
namespace Expr
variable {S:Type u}
@[simp] lemma liftRen_id:liftRen id = id:=by
  funext n
  cases n <;> rfl
lemma liftRen_comp (ρ τ:Nat -> Nat):liftRen (ρ ∘ τ) = liftRen ρ ∘ liftRen τ:=by
  funext n
  cases n <;> rfl
lemma ren_comp (M:Expr S) (ρ τ:Nat -> Nat):
    rename ρ (rename τ M) = rename (ρ ∘ τ) M:=by
  induction M generalizing ρ τ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [rename,ihf,iha]
  | lam A b ihA ihb => simp only [rename,ihA,ihb,liftRen_comp]
  | pi A B ihA ihB => simp only [rename,ihA,ihB,liftRen_comp]
@[simp] lemma liftSub_succ (σ:Nat -> Expr S) (n:Nat):
    liftSub σ (n + 1) = rename Nat.succ (σ n):=rfl
@[simp] lemma liftSub_var:liftSub (var:Nat -> Expr S) = var:=by
  funext n
  cases n <;> rfl
@[simp] lemma sub_var (M:Expr S):subst var M = M:=by
  induction M with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp [subst,ihf,iha]
  | lam A b ihA ihb => simp [subst,ihA,ihb]
  | pi A B ihA ihB => simp [subst,ihA,ihB]
lemma sub_ren (M:Expr S) (σ:Nat -> Expr S) (ρ:Nat -> Nat):
    subst σ (rename ρ M) = subst (σ ∘ ρ) M:=by
  have hlift:∀ (σ:Nat -> Expr S) (ρ:Nat -> Nat),
      liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ):=by
    intro σ ρ
    funext n
    cases n <;> rfl
  induction M generalizing σ ρ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [rename,subst,ihf,iha]
  | lam A b ihA ihb => simp only [rename,subst,ihA,ihb,hlift]
  | pi A B ihA ihB => simp only [rename,subst,ihA,ihB,hlift]
lemma ren_sub (M:Expr S) (ρ:Nat -> Nat) (σ:Nat -> Expr S):
    rename ρ (subst σ M) = subst (fun n => rename ρ (σ n)) M:=by
  have hlift:∀ (ρ:Nat -> Nat) (σ:Nat -> Expr S),
      (fun n => rename (liftRen ρ) (liftSub σ n)) =
        liftSub (fun n => rename ρ (σ n)):=by
    intro ρ σ
    funext n
    cases n with
    | zero => rfl
    | succ n =>
        simp only [liftSub_succ,ren_comp]
        rfl
  induction M generalizing ρ σ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [subst,rename,ihf,iha]
  | lam A b ihA ihb => simp only [subst,rename,ihA,ihb,hlift]
  | pi A B ihA ihB => simp only [subst,rename,ihA,ihB,hlift]
lemma sub_sub (M:Expr S) (σ τ:Nat -> Expr S):
    subst σ (subst τ M) = subst (fun n => subst σ (τ n)) M:=by
  have hlift:∀ (σ τ:Nat -> Expr S),
      (fun n => subst (liftSub σ) (liftSub τ n)) =
        liftSub (fun n => subst σ (τ n)):=by
    intro σ τ
    funext n
    cases n with
    | zero => rfl
    | succ n =>
        simp only [liftSub_succ,sub_ren,ren_sub]
        rfl
  induction M generalizing σ τ with
  | var n => rfl
  | sort s => rfl
  | app f a ihf iha => simp only [subst,ihf,iha]
  | lam A b ihA ihb => simp only [subst,ihA,ihb,hlift]
  | pi A B ihA ihB => simp only [subst,ihA,ihB,hlift]
lemma instRen (b a:Expr S) (ρ:Nat -> Nat):
    (b.rename (liftRen ρ)).instantiate (a.rename ρ) = (b.instantiate a).rename ρ:=by
  simp only [instantiate,sub_ren,ren_sub]
  congr 1
  funext n
  cases n <;> rfl
lemma instSub (b a:Expr S) (σ:Nat -> Expr S):
    (b.subst (liftSub σ)).instantiate (a.subst σ) = (b.instantiate a).subst σ:=by
  simp only [instantiate,sub_sub]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
      simp only [liftSub_succ,sub_ren]
      exact sub_var (σ n)
end Expr
end S_wpc_barendregt_geuvers_klop
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop
universe u
inductive Parallel {S:Type u}:Expr S -> Expr S -> Prop
  | var (n):Parallel (.var n) (.var n)
  | sort (s):Parallel (.sort s) (.sort s)
  | app {f f' a a'}:Parallel f f' -> Parallel a a' ->
      Parallel (.app f a) (.app f' a')
  | lam {A A' b b'}:Parallel A A' -> Parallel b b' ->
      Parallel (.lam A b) (.lam A' b')
  | pi {A A' B B'}:Parallel A A' -> Parallel B B' ->
      Parallel (.pi A B) (.pi A' B')
  | head {b b' a a'} (A):Parallel b b' -> Parallel a a' ->
      Parallel (.app (.lam A b) a) (b'.instantiate a')
namespace Parallel
variable {S:Type u} {M N:Expr S}
lemma refl (M:Expr S):Parallel M M:=by
  induction M with
  | var n => exact .var n
  | sort s => exact .sort s
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ ihA ihB => exact .pi ihA ihB
lemma of_beta (h:Beta M N):Parallel M N:=by
  induction h with
  | head A b a => exact .head A (refl b) (refl a)
  | app_left _ ih => exact .app ih (refl _)
  | app_right _ ih => exact .app (refl _) ih
  | lam_domain _ ih => exact .lam ih (refl _)
  | lam_body _ ih => exact .lam (refl _) ih
  | pi_domain _ ih => exact .pi ih (refl _)
  | pi_body _ ih => exact .pi (refl _) ih
lemma rename (h:Parallel M N) (ρ:Nat -> Nat):
    Parallel (M.rename ρ) (N.rename ρ):=by
  induction h generalizing ρ with
  | var n => exact .var _
  | sort s => exact .sort _
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | lam _ _ ihA ihb => exact .lam (ihA ρ) (ihb (Expr.liftRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (Expr.liftRen ρ))
  | head A _ _ ihb iha =>
      simpa only [Expr.rename,← Expr.instRen] using
        (Parallel.head (A.rename ρ) (ihb (Expr.liftRen ρ)) (iha ρ))
lemma subst (h:Parallel M N) (σ τ:Nat -> Expr S)
    (hστ:∀ n,Parallel (σ n) (τ n)):Parallel (M.subst σ) (N.subst τ):=by
  have hlift (σ τ:Nat -> Expr S) (hστ:∀ n,Parallel (σ n) (τ n)):
      ∀ n,Parallel (Expr.liftSub σ n) (Expr.liftSub τ n):=by
    intro n
    cases n with
    | zero => exact .var 0
    | succ n => exact (hστ n).rename Nat.succ
  induction h generalizing σ τ with
  | var n => exact hστ n
  | sort s => exact .sort s
  | app _ _ ihf iha => exact .app (ihf σ τ hστ) (iha σ τ hστ)
  | lam _ _ ihA ihb => exact .lam (ihA σ τ hστ) (ihb _ _ (hlift σ τ hστ))
  | pi _ _ ihA ihB => exact .pi (ihA σ τ hστ) (ihB _ _ (hlift σ τ hστ))
  | head A _ _ ihb iha =>
      simpa only [Expr.subst,← Expr.instSub] using
        (Parallel.head (A.subst σ) (ihb _ _ (hlift σ τ hστ)) (iha σ τ hστ))
lemma instantiate {b b' a a':Expr S} (hb:Parallel b b') (ha:Parallel a a'):
    Parallel (b.instantiate a) (b'.instantiate a'):=by
  apply hb.subst
  intro n
  cases n with
  | zero => exact ha
  | succ n => exact .var n
end Parallel
namespace Expr
variable {S:Type u}
def develop:Expr S -> Expr S
  | var n => var n
  | sort s => sort s
  | app (lam _ b) a => (develop b).instantiate (develop a)
  | app f a => app (develop f) (develop a)
  | lam A b => lam (develop A) (develop b)
  | pi A B => pi (develop A) (develop B)
end Expr
namespace Parallel
variable {S:Type u} {M N:Expr S}
lemma triangle (h:Parallel M N):Parallel N M.develop:=by
  induction h with
  | var n => exact .var n
  | sort s => exact .sort s
  | @app f f' a a' hf ha ihf iha =>
      cases f with
      | var n => exact .app ihf iha
      | sort s => exact .app ihf iha
      | app f b => exact .app ihf iha
      | pi A B => exact .app ihf iha
      | lam A b =>
          cases hf with
          | lam hA hb =>
              cases ihf with
              | lam ihA ihb => exact .head _ ihb iha
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | head A _ _ ihb iha => exact ihb.instantiate iha
lemma diamond {a b c:Expr S} (hab:Parallel a b) (hac:Parallel a c):
    ∃ d,Parallel b d /\ Parallel c d:=⟨a.develop,hab.triangle,hac.triangle⟩
end Parallel
abbrev Reduces {S:Type u}:=Relation.ReflTransGen (@Beta S)
namespace Reduces
variable {S:Type u} {f f' a a' A A' b b':Expr S}
lemma app (hf:Reduces f f') (ha:Reduces a a'):
    Reduces (.app f a) (.app f' a'):=by
  exact (hf.lift (fun x => Expr.app x a) (fun _ _ h => Beta.app_left h)).trans
    (ha.lift (fun x => Expr.app f' x) (fun _ _ h => Beta.app_right h))
lemma lam (hA:Reduces A A') (hb:Reduces b b'):
    Reduces (.lam A b) (.lam A' b'):=by
  exact (hA.lift (fun x => Expr.lam x b) (fun _ _ h => Beta.lam_domain h)).trans
    (hb.lift (fun x => Expr.lam A' x) (fun _ _ h => Beta.lam_body h))
lemma pi (hA:Reduces A A') (hb:Reduces b b'):
    Reduces (.pi A b) (.pi A' b'):=by
  exact (hA.lift (fun x => Expr.pi x b) (fun _ _ h => Beta.pi_domain h)).trans
    (hb.lift (fun x => Expr.pi A' x) (fun _ _ h => Beta.pi_body h))
end Reduces
namespace Parallel
variable {S:Type u} {M N:Expr S}
lemma reduces (h:Parallel M N):Reduces M N:=by
  induction h with
  | var n => exact .refl
  | sort s => exact .refl
  | app _ _ ihf iha => exact Reduces.app ihf iha
  | lam _ _ ihA ihb => exact Reduces.lam ihA ihb
  | pi _ _ ihA ihB => exact Reduces.pi ihA ihB
  | head A _ _ ihb iha =>
      exact (Reduces.app (Reduces.lam .refl ihb) iha).tail (.head _ _ _)
lemma rtc_reduces {M N:Expr S} (h:Relation.ReflTransGen Parallel M N):
    Reduces M N:=Relation.reflTransGen_closed (fun _ _ h => h.reduces) _ _ h
end Parallel
namespace Reduces
variable {S:Type u} {M N:Expr S}
lemma parallel (h:Reduces M N):Relation.ReflTransGen Parallel M N:=
  Relation.ReflTransGen.mono (fun _ _ h => Parallel.of_beta h) _ _ h
lemma confluent {a b c:Expr S} (hab:Reduces a b) (hac:Reduces a c):
    Relation.Join Reduces b c:=by
  have hd:∀ a b c:Expr S,Parallel a b -> Parallel a c ->
      ∃ d,Relation.ReflGen Parallel b d /\ Relation.ReflTransGen Parallel c d:=by
    intro a b c hab hac
    obtain ⟨d,hb,hc⟩:=Parallel.diamond hab hac
    exact ⟨d,.single hb,.single hc⟩
  obtain ⟨d,hb,hc⟩:=Relation.church_rosser hd hab.parallel hac.parallel
  exact ⟨d,Parallel.rtc_reduces hb,Parallel.rtc_reduces hc⟩
end Reduces
namespace Converts
variable {S:Type u} {M N:Expr S}
lemma join (h:Converts M N):Relation.Join Reduces M N:=by
  induction h with
  | rel a b h => exact ⟨b,.single h,.refl⟩
  | refl a => exact ⟨a,.refl,.refl⟩
  | symm a b _ ih =>
      obtain ⟨c,ha,hb⟩:=ih
      exact ⟨c,hb,ha⟩
  | trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨d,ha,hb⟩:=ih₁
      obtain ⟨e,hb',hc⟩:=ih₂
      obtain ⟨f,hd,he⟩:=Reduces.confluent hb hb'
      exact ⟨f,ha.trans hd,hc.trans he⟩
end Converts
namespace Normal
variable {S:Type u} {M N:Expr S}
lemma reduces_eq (hM:Normal M) (h:Reduces M N):M = N:=by
  induction h with
  | refl => rfl
  | @tail N N' _ h ih => exact False.elim (hM N' (ih ▸ h))
lemma eq_of_converts (hM:Normal M) (hN:Normal N) (h:Converts M N):M = N:=by
  obtain ⟨K,hMK,hNK⟩:=h.join
  exact (hM.reduces_eq hMK).trans (hN.reduces_eq hNK).symm
end Normal
namespace Reduces
variable {S:Type u} {A B N:Expr S}
lemma converts {M N:Expr S} (h:Reduces M N):Converts M N:=
  Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h
end Reduces
end S_wpc_barendregt_geuvers_klop
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop
universe u
namespace Expr
variable {S:Type u}
noncomputable def normalForm (M:Expr S):Expr S:=by
  classical
  exact if h:WeaklyNormalizing M then Classical.choose h else M
lemma normalForm_spec {M:Expr S} (h:WeaklyNormalizing M):
    Reduces M M.normalForm /\ Normal M.normalForm:=by
  rw [normalForm,dif_pos h]
  exact Classical.choose_spec h
lemma normalForm_eq {M N:Expr S} (hr:Reduces M N) (hn:Normal N):
    M.normalForm = N:=by
  have h:WeaklyNormalizing M:=⟨N,hr,hn⟩
  obtain ⟨hm,hnm⟩:=normalForm_spec h
  exact hnm.eq_of_converts hn (.trans _ _ _ (.symm _ _ hm.converts) hr.converts)
@[simp] lemma normalForm_of_normal {M:Expr S} (h:Normal M):M.normalForm = M:=
  normalForm_eq .refl h
end Expr
namespace HasType
variable {S:Type u} {P:Specification S} {Γ:List (Expr S)} {M A:Expr S}
lemma weaklyNormalizing (h:HasType P Γ M A) (hw:SystemWeaklyNormalizing P):
    WeaklyNormalizing M:=hw Γ h.valid M ⟨A,.inl h⟩
end HasType
namespace Normal
variable {S:Type u}
lemma rename {M:Expr S} (h:Normal M) (ρ:Nat -> Nat):
    Normal (M.rename ρ):=by
  induction M generalizing ρ with
  | var n => exact Normal.var _
  | sort s => exact Normal.sort _
  | pi A B ihA ihB => exact (ihA h.pi_domain ρ).pi (ihB h.pi_body _)
  | lam A b ihA ihb => exact (ihA h.lam_domain ρ).lam (ihb h.lam_body _)
  | app f a ihf iha =>
      have hf:=ihf h.app_left ρ
      have ha:=iha h.app_right ρ
      cases f with
      | lam D b => exact False.elim (h _ (.head D b a))
      | var n | sort s | app f b | pi D B =>
          intro N hN
          cases hN with
          | app_left hr => exact hf _ hr
          | app_right hr => exact ha _ hr
end Normal
end S_wpc_barendregt_geuvers_klop
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u
inductive Mode
  | data
  | proof
  deriving DecidableEq
inductive Label
  | dd
  | dp
  | pp
  deriving DecidableEq
def Label.domain:Label -> Mode
  | .dd | .dp => .data
  | .pp => .proof
def Label.result:Label -> Mode
  | .dd => .data
  | .dp | .pp => .proof
inductive Tm (S:Type u):Type u
  | var:Nat -> Tm S
  | sort:S -> Tm S
  | app:Label -> Tm S -> Tm S -> Tm S
  | lam:Label -> Tm S -> Tm S -> Tm S
  | pi:Label -> Tm S -> Tm S -> Tm S
  deriving DecidableEq
abbrev SubEnv (S:Type u):=Nat -> Tm S
abbrev Ctx (S:Type u):=List (Tm S)
abbrev Modes:=Nat -> Mode
namespace Tm
variable {S:Type u}
abbrev liftRen:=S_wpc_barendregt_geuvers_klop.Expr.liftRen
def rename (ρ:Nat -> Nat):Tm S -> Tm S
  | .var n => .var (ρ n)
  | .sort s => .sort s
  | .app l f a => .app l (rename ρ f) (rename ρ a)
  | .lam l A b => .lam l (rename ρ A) (rename (liftRen ρ) b)
  | .pi l A B => .pi l (rename ρ A) (rename (liftRen ρ) B)
def liftSub (σ:SubEnv S):SubEnv S
  | 0 => .var 0
  | n+1 => (σ n).rename Nat.succ
def subst (σ:SubEnv S):Tm S -> Tm S
  | .var n => σ n
  | .sort s => .sort s
  | .app l f a => .app l (subst σ f) (subst σ a)
  | .lam l A b => .lam l (subst σ A) (subst (liftSub σ) b)
  | .pi l A B => .pi l (subst σ A) (subst (liftSub σ) B)
def single (a:Tm S):SubEnv S
  | 0 => a
  | n+1 => .var n
def instantiate (b a:Tm S):Tm S:=b.subst (single a)
def erase:Tm S -> S_wpc_barendregt_geuvers_klop.Expr S
  | .var n => .var n
  | .sort s => .sort s
  | .app _ f a => .app f.erase a.erase
  | .lam _ A b => .lam A.erase b.erase
  | .pi _ A B => .pi A.erase B.erase
@[simp] lemma ren_id (M:Tm S):M.rename id = M:=by
  induction M <;> simp_all [rename,liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen_id]
lemma ren_comp (M:Tm S) (ρ τ:Nat -> Nat):
    (M.rename τ).rename ρ = M.rename (ρ ∘ τ):=by
  induction M generalizing ρ τ <;>
    simp_all only [rename,Function.comp_apply,S_wpc_barendregt_geuvers_klop.Expr.liftRen_comp]
@[simp] lemma sub_var (M:Tm S):M.subst .var = M:=by
  have h:liftSub (var:SubEnv S) = var:=by funext n; cases n <;> rfl
  induction M <;> simp_all only [subst]
lemma sub_ren (M:Tm S) (σ:SubEnv S) (ρ:Nat -> Nat):
    (M.rename ρ).subst σ = M.subst (σ ∘ ρ):=by
  have h:∀ (σ:SubEnv S) (ρ:Nat -> Nat),
      liftSub σ ∘ liftRen ρ = liftSub (σ ∘ ρ):=by
    intro σ ρ; funext n; cases n <;> rfl
  induction M generalizing σ ρ <;> simp_all only [rename,subst,Function.comp_apply]
lemma sub_var_ren (M:Tm S) (ρ:Nat -> Nat):
    M.subst (var ∘ ρ) = M.rename ρ:=by
  rw [← sub_ren,sub_var]
lemma ren_sub (M:Tm S) (ρ:Nat -> Nat) (σ:SubEnv S):
    (M.subst σ).rename ρ = M.subst (fun n => (σ n).rename ρ):=by
  have h:∀ (ρ:Nat -> Nat) (σ:SubEnv S),
      (fun n => (liftSub σ n).rename (liftRen ρ)) = liftSub (fun n => (σ n).rename ρ):=by
    intro ρ σ; funext n; cases n with
    | zero => rfl
    | succ n => simp only [liftSub,ren_comp]; rfl
  induction M generalizing ρ σ <;> simp_all only [subst,rename]
lemma sub_sub (M:Tm S) (σ τ:SubEnv S):
    (M.subst τ).subst σ = M.subst (fun n => (τ n).subst σ):=by
  have h:∀ (σ τ:SubEnv S),
      (fun n => (liftSub τ n).subst (liftSub σ)) = liftSub (fun n => (τ n).subst σ):=by
    intro σ τ; funext n; cases n with
    | zero => rfl
    | succ n => simp only [liftSub,sub_ren,ren_sub]; rfl
  induction M generalizing σ τ <;> simp_all only [subst]
lemma instRen (b a:Tm S) (ρ:Nat -> Nat):
    (b.rename (liftRen ρ)).instantiate (a.rename ρ) = (b.instantiate a).rename ρ:=by
  simp only [instantiate,sub_ren,ren_sub]
  congr 1; funext n; cases n <;> rfl
lemma instSub (b a:Tm S) (σ:SubEnv S):
    (b.subst (liftSub σ)).instantiate (a.subst σ) = (b.instantiate a).subst σ:=by
  simp only [instantiate,sub_sub]
  congr 1; funext n; cases n with
  | zero => rfl
  | succ n => simp only [liftSub,sub_ren]; exact sub_var (σ n)
@[simp] lemma erase_ren (M:Tm S) (ρ:Nat -> Nat):
    (M.rename ρ).erase = M.erase.rename ρ:=by
  induction M generalizing ρ <;> simp_all only [rename,erase,S_wpc_barendregt_geuvers_klop.Expr.rename]
lemma erase_liftSub (σ:SubEnv S):
    (fun n => (liftSub σ n).erase) = S_wpc_barendregt_geuvers_klop.Expr.liftSub (fun n => (σ n).erase):=by
  funext n; cases n <;> simp only [liftSub,erase,erase_ren,S_wpc_barendregt_geuvers_klop.Expr.liftSub]
@[simp] lemma erase_sub (M:Tm S) (σ:SubEnv S):
    (M.subst σ).erase = M.erase.subst (fun n => (σ n).erase):=by
  induction M generalizing σ <;> simp_all only [subst,erase,S_wpc_barendregt_geuvers_klop.Expr.subst,erase_liftSub]
@[simp] lemma erase_instantiate (b a:Tm S):
    (b.instantiate a).erase = b.erase.instantiate a.erase:=by
  simp only [instantiate,erase_sub,S_wpc_barendregt_geuvers_klop.Expr.instantiate]
  congr 1; funext n; cases n <;> rfl
end Tm
inductive Beta {S:Type u}:Tm S -> Tm S -> Prop
  | head (l A b a):Beta (.app l (.lam l A b) a) (b.instantiate a)
  | app_left {l f f' a}:Beta f f' -> Beta (.app l f a) (.app l f' a)
  | app_right {l f a a'}:Beta a a' -> Beta (.app l f a) (.app l f a')
  | lam_domain {l A A' b}:Beta A A' -> Beta (.lam l A b) (.lam l A' b)
  | lam_body {l A b b'}:Beta b b' -> Beta (.lam l A b) (.lam l A b')
  | pi_domain {l A A' B}:Beta A A' -> Beta (.pi l A B) (.pi l A' B)
  | pi_body {l A B B'}:Beta B B' -> Beta (.pi l A B) (.pi l A B')
def Converts {S:Type u}:Tm S -> Tm S -> Prop:=Relation.EqvGen Beta
abbrev Reduces {S:Type u}:Tm S -> Tm S -> Prop:=Relation.ReflTransGen Beta
namespace Beta
variable {S:Type u} {M N:Tm S}
lemma erase (h:Beta M N):S_wpc_barendregt_geuvers_klop.Beta M.erase N.erase:=by
  induction h with
  | head l A b a => simpa only [Tm.erase,Tm.erase_instantiate] using
      (S_wpc_barendregt_geuvers_klop.Beta.head A.erase b.erase a.erase)
  | app_left h ih => exact .app_left ih
  | app_right h ih => exact .app_right ih
  | lam_domain h ih => exact .lam_domain ih
  | lam_body h ih => exact .lam_body ih
  | pi_domain h ih => exact .pi_domain ih
  | pi_body h ih => exact .pi_body ih
end Beta
inductive Parallel {S:Type u}:Tm S -> Tm S -> Prop
  | var (n):Parallel (.var n) (.var n)
  | sort (s):Parallel (.sort s) (.sort s)
  | app {l f f' a a'}:Parallel f f' -> Parallel a a' ->
      Parallel (.app l f a) (.app l f' a')
  | lam {l A A' b b'}:Parallel A A' -> Parallel b b' ->
      Parallel (.lam l A b) (.lam l A' b')
  | pi {l A A' B B'}:Parallel A A' -> Parallel B B' ->
      Parallel (.pi l A B) (.pi l A' B')
  | head {l b b' a a'} (A):Parallel b b' -> Parallel a a' ->
      Parallel (.app l (.lam l A b) a) (b'.instantiate a')
namespace Parallel
variable {S:Type u} {M N:Tm S}
lemma refl (M:Tm S):Parallel M M:=by
  induction M with
  | var n => exact .var n
  | sort s => exact .sort s
  | app _ _ _ ihf iha => exact .app ihf iha
  | lam _ _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ _ ihA ihB => exact .pi ihA ihB
lemma of_beta (h:Beta M N):Parallel M N:=by
  induction h with
  | head l A b a => exact .head A (refl b) (refl a)
  | app_left _ ih => exact .app ih (refl _)
  | app_right _ ih => exact .app (refl _) ih
  | lam_domain _ ih => exact .lam ih (refl _)
  | lam_body _ ih => exact .lam (refl _) ih
  | pi_domain _ ih => exact .pi ih (refl _)
  | pi_body _ ih => exact .pi (refl _) ih
lemma rename (h:Parallel M N) (ρ:Nat -> Nat):
    Parallel (M.rename ρ) (N.rename ρ):=by
  induction h generalizing ρ with
  | var n => exact .var _
  | sort s => exact .sort _
  | app _ _ ihf iha => exact .app (ihf ρ) (iha ρ)
  | lam _ _ ihA ihb => exact .lam (ihA ρ) (ihb (Tm.liftRen ρ))
  | pi _ _ ihA ihB => exact .pi (ihA ρ) (ihB (Tm.liftRen ρ))
  | head A _ _ ihb iha =>
      simpa only [Tm.rename,← Tm.instRen] using
        (Parallel.head (A.rename ρ) (ihb (Tm.liftRen ρ)) (iha ρ))
lemma subst (h:Parallel M N) (σ τ:SubEnv S)
    (hστ:∀ n,Parallel (σ n) (τ n)):Parallel (M.subst σ) (N.subst τ):=by
  have hlift (σ τ:SubEnv S) (hστ:∀ n,Parallel (σ n) (τ n)):
      ∀ n,Parallel (Tm.liftSub σ n) (Tm.liftSub τ n):=by
    intro n
    cases n with
    | zero => exact .var 0
    | succ n => exact (hστ n).rename Nat.succ
  induction h generalizing σ τ with
  | var n => exact hστ n
  | sort s => exact .sort s
  | app _ _ ihf iha => exact .app (ihf σ τ hστ) (iha σ τ hστ)
  | lam _ _ ihA ihb => exact .lam (ihA σ τ hστ) (ihb _ _ (hlift σ τ hστ))
  | pi _ _ ihA ihB => exact .pi (ihA σ τ hστ) (ihB _ _ (hlift σ τ hστ))
  | head A _ _ ihb iha =>
      simpa only [Tm.subst,← Tm.instSub] using
        (Parallel.head (A.subst σ) (ihb _ _ (hlift σ τ hστ)) (iha σ τ hστ))
lemma instantiate {b b' a a':Tm S} (hb:Parallel b b') (ha:Parallel a a'):
    Parallel (b.instantiate a) (b'.instantiate a'):=by
  apply hb.subst
  intro n
  cases n with
  | zero => exact ha
  | succ n => exact .var n
end Parallel
namespace Tm
variable {S:Type u}
def develop:Tm S -> Tm S
  | var n => var n
  | sort s => sort s
  | app l (lam k A b) a =>
      if l = k then (develop b).instantiate (develop a)
      else app l (lam k (develop A) (develop b)) (develop a)
  | app l f a => app l (develop f) (develop a)
  | lam l A b => lam l (develop A) (develop b)
  | pi l A B => pi l (develop A) (develop B)
end Tm
namespace Parallel
variable {S:Type u} {M N:Tm S}
lemma triangle (h:Parallel M N):Parallel N M.develop:=by
  induction h with
  | var n => exact .var n
  | sort s => exact .sort s
  | @app l f f' a a' hf ha ihf iha =>
      cases f with
      | var n => exact .app ihf iha
      | sort s => exact .app ihf iha
      | app k f b => exact .app ihf iha
      | pi k A B => exact .app ihf iha
      | lam k A b =>
          by_cases hl:l = k
          . subst k
            cases hf with
            | lam hA hb =>
                cases ihf with
                | lam ihA ihb => simpa only [Tm.develop,if_pos rfl,ite_true] using
                    (Parallel.head (l:=l) _ ihb iha)
          . simpa only [Tm.develop,if_neg hl] using (Parallel.app (l:=l) ihf iha)
  | lam _ _ ihA ihb => exact .lam ihA ihb
  | pi _ _ ihA ihB => exact .pi ihA ihB
  | head A _ _ ihb iha =>
      simpa only [Tm.develop,if_pos rfl,ite_true] using ihb.instantiate iha
end Parallel
namespace Reduces
variable {S:Type u} {l:Label} {f f' a a' A A' b b':Tm S}
lemma app (hf:Reduces f f') (ha:Reduces a a'):
    Reduces (.app l f a) (.app l f' a'):=by
  exact (hf.lift (fun x => Tm.app l x a) (fun _ _ h => Beta.app_left h)).trans
    (ha.lift (fun x => Tm.app l f' x) (fun _ _ h => Beta.app_right h))
lemma lam (hA:Reduces A A') (hb:Reduces b b'):
    Reduces (.lam l A b) (.lam l A' b'):=by
  exact (hA.lift (fun x => Tm.lam l x b) (fun _ _ h => Beta.lam_domain h)).trans
    (hb.lift (fun x => Tm.lam l A' x) (fun _ _ h => Beta.lam_body h))
lemma pi (hA:Reduces A A') (hb:Reduces b b'):
    Reduces (.pi l A b) (.pi l A' b'):=by
  exact (hA.lift (fun x => Tm.pi l x b) (fun _ _ h => Beta.pi_domain h)).trans
    (hb.lift (fun x => Tm.pi l A' x) (fun _ _ h => Beta.pi_body h))
end Reduces
namespace Parallel
variable {S:Type u} {M N:Tm S}
lemma reduces (h:Parallel M N):Reduces M N:=by
  induction h with
  | var n => exact .refl
  | sort s => exact .refl
  | app _ _ ihf iha => exact Reduces.app ihf iha
  | lam _ _ ihA ihb => exact Reduces.lam ihA ihb
  | pi _ _ ihA ihB => exact Reduces.pi ihA ihB
  | head A _ _ ihb iha =>
      exact (Reduces.app (Reduces.lam .refl ihb) iha).tail (.head _ _ _ _)
lemma rtc_reduces {M N:Tm S} (h:Relation.ReflTransGen Parallel M N):
    Reduces M N:=Relation.reflTransGen_closed (fun _ _ h => h.reduces) _ _ h
end Parallel
namespace Converts
variable {S:Type u} {M N:Tm S}
lemma action {α:Type*} {r:α -> α -> Prop} [IsEquiv α r] (h:Converts M N)
    (F:Tm S -> α) (step:∀ {x y},Beta x y -> r (F x) (F y)):r (F M) (F N):=
  Relation.EqvGen.eqvGen_le (r':=Function.onFun r F) (fun _ _ e => step e) _ _ h
lemma join (h:Converts M N):Relation.Join Reduces M N:=by
  let paths:=Relation.ReflTransGen (@Parallel S)
  let _:IsEquiv _ (Relation.Join paths):=(Relation.equivalence_join_reflTransGen
    (fun a _ _ hb hc => ⟨a.develop,.single hb.triangle,.single hc.triangle⟩)).isEquiv
  obtain ⟨_,hb,hc⟩:=h.action (r:=Relation.Join paths) id
    (fun step => ⟨_,.single (Parallel.of_beta step),.refl⟩)
  exact ⟨_,Parallel.rtc_reduces hb,Parallel.rtc_reduces hc⟩
end Converts
namespace Reduces
variable {S:Type u} {l:Label} {A B N:Tm S}
lemma pi_inv (h:Reduces (.pi l A B) N):
    ∃ A' B',N = .pi l A' B' /\ Reduces A A' /\ Reduces B B':=by
  induction h with
  | refl => exact ⟨A,B,rfl,.refl,.refl⟩
  | tail _ h ih =>
      obtain ⟨A',B',rfl,hA,hB⟩:=ih
      cases h with
      | pi_domain h => exact ⟨_,_,rfl,hA.tail h,hB⟩
      | pi_body h => exact ⟨_,_,rfl,hA,hB.tail h⟩
lemma converts {M N:Tm S} (h:Reduces M N):Converts M N:=
  Relation.EqvGen.reflTransGen_le_eqvGen _ _ _ h
end Reduces
namespace Converts
variable {S:Type u}
lemma product_compatibility {l k:Label} {A B A' B':Tm S}
    (h:Converts (.pi l A B) (.pi k A' B')):l = k /\ Converts A A' /\ Converts B B':=by
  obtain ⟨T,hT,hT'⟩:=h.join
  obtain ⟨D,E,hDE,hA,hB⟩:=hT.pi_inv
  obtain ⟨D',E',hDE',hA',hB'⟩:=hT'.pi_inv
  have heq:=Tm.pi.inj (hDE.symm.trans hDE')
  obtain ⟨rfl,rfl,rfl⟩:=heq
  exact ⟨rfl,.trans _ _ _ hA.converts (.symm _ _ hA'.converts),
    .trans _ _ _ hB.converts (.symm _ _ hB'.converts)⟩
end Converts
inductive Ty {S:Type u} (P:Specification S):
    Ctx S -> Tm S -> Tm S -> Prop
  | ax {s t}:P.sortAxioms s t -> Ty P [] (.sort s) (.sort t)
  | var {Γ A s}:Ty P Γ A (.sort s) ->
      Ty P (A :: Γ) (.var 0) (A.rename Nat.succ)
  | weaken {Γ M B A s}:Ty P Γ M B -> Ty P Γ A (.sort s) ->
      Ty P (A :: Γ) (M.rename Nat.succ) (B.rename Nat.succ)
  | product {l Γ A B s₁ s₂ s₃}:Ty P Γ A (.sort s₁) ->
      Ty P (A :: Γ) B (.sort s₂) -> P.rule s₁ s₂ s₃ ->
      Ty P Γ (.pi l A B) (.sort s₃)
  | abstraction {l Γ A b B s}:Ty P (A :: Γ) b B ->
      Ty P Γ (.pi l A B) (.sort s) ->
      Ty P Γ (.lam l A b) (.pi l A B)
  | application {l Γ f a A B}:Ty P Γ f (.pi l A B) ->
      Ty P Γ a A -> Ty P Γ (.app l f a) (B.instantiate a)
  | conversion {Γ M A B s}:Ty P Γ M A -> Ty P Γ B (.sort s) ->
      Converts A B -> Ty P Γ M B
inductive ValidContext {S:Type u} (P:Specification S):Ctx S -> Prop
  | nil:ValidContext P []
  | cons {Γ A s}:ValidContext P Γ -> Ty P Γ A (.sort s) ->
      ValidContext P (A :: Γ)
namespace Ty
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {M A:Tm S}
lemma valid (h:Ty P Γ M A):ValidContext P Γ:=by
  induction h with
  | ax _ => exact .nil
  | var h ih => exact .cons ih h
  | weaken _ h _ ih => exact .cons ih h
  | product _ _ _ ih _ => exact ih
  | abstraction _ _ _ ih => exact ih
  | application _ _ ih _ => exact ih
  | conversion _ _ _ ih _ => exact ih
end Ty
namespace Tm
variable {S:Type u}
@[simp] lemma liftSub_zero (σ:SubEnv S):liftSub σ 0 = var 0:=rfl
@[simp] lemma liftSub_succ (σ:SubEnv S) (n:Nat):
    liftSub σ (n+1) = (σ n).rename Nat.succ:=rfl
end Tm
inductive Lookup {S:Type u}:Ctx S -> Nat -> Tm S -> Prop
  | zero (A Γ):Lookup (A :: Γ) 0 (A.rename Nat.succ)
  | succ {Γ n A} (B):Lookup Γ n A -> Lookup (B :: Γ) (n + 1) (A.rename Nat.succ)
namespace Ty
variable {S:Type u} {P:Specification S}
lemma sort_of_valid {Γ:Ctx S} (hΓ:ValidContext P Γ)
    {s t:S} (hst:P.sortAxioms s t):Ty P Γ (.sort s) (.sort t):=by
  induction hΓ with
  | nil => exact .ax hst
  | cons _ hA ih => exact .weaken ih hA
lemma product_domain {Γ:Ctx S} {M T:Tm S} (h:Ty P Γ M T):
    ∀ l A B,M = .pi l A B -> ∃ s,Ty P Γ A (.sort s):=by
  induction h with
  | ax h => intro l A B heq; cases heq
  | var h ih => intro l A B heq; cases heq
  | @weaken Γ M T C s hM hC ihM ihC =>
      intro l A B heq
      cases M with
      | var n => cases heq
      | sort t => cases heq
      | app k f a => cases heq
      | lam k D b => cases heq
      | pi k D E =>
          obtain ⟨rfl,rfl,rfl⟩:=Tm.pi.inj heq
          obtain ⟨t,ht⟩:=ihM k D E rfl
          exact ⟨t,.weaken ht hC⟩
  | product hA hB hr ihA ihB =>
      intro l A B heq
      cases heq
      exact ⟨_,hA⟩
  | abstraction hb hT ihb ihT => intro l A B heq; cases heq
  | application hf ha ihf iha => intro l A B heq; cases heq
  | conversion hM hB hconv ihM ihB => exact ihM
end Ty
namespace Converts
variable {S:Type u} {M N:Tm S}
lemma subst (h:Converts M N) (σ:SubEnv S):
    Converts (M.subst σ) (N.subst σ):=
  h.action (r:=Relation.EqvGen Beta) (Tm.subst σ) fun step =>
    ((Parallel.of_beta step).subst σ σ (fun n => Parallel.refl (σ n))).reduces.converts
lemma rename (h:Converts M N) (ρ:Nat -> Nat):
    Converts (M.rename ρ) (N.rename ρ):=by
  simpa only [Tm.sub_var_ren] using h.subst (Tm.var ∘ ρ)
end Converts
def TypedSubstitution {S:Type u} (P:Specification S)
    (Γ Δ:Ctx S) (σ:SubEnv S):Prop:=
  ∀ n A,Lookup Γ n A -> Ty P Δ (σ n) (A.subst σ)
namespace TypedSubstitution
variable {S:Type u} {P:Specification S} {Γ Δ:Ctx S}
    {σ:SubEnv S}
lemma tail {A:Tm S} (hσ:TypedSubstitution P (A :: Γ) Δ σ):
    TypedSubstitution P Γ Δ (σ ∘ Nat.succ):=by
  intro n B hB
  have h:=hσ (n + 1) (B.rename Nat.succ) (.succ A hB)
  simpa only [Tm.sub_ren,Function.comp_def] using h
lemma lift {A:Tm S} {s:S} (hσ:TypedSubstitution P Γ Δ σ)
    (hA:Ty P Δ (A.subst σ) (.sort s)):
    TypedSubstitution P (A :: Γ) (A.subst σ :: Δ) (Tm.liftSub σ):=by
  intro n B hn
  cases hn with
  | zero =>
      have ht:=Ty.var hA
      simpa only [Tm.liftSub_zero,Tm.sub_ren,Tm.ren_sub,
        Tm.liftSub_succ,Function.comp_def] using ht
  | succ C hn =>
      have ht:=Ty.weaken (hσ _ _ hn) hA
      simpa only [Tm.liftSub_succ,Tm.ren_sub,Tm.sub_ren,
        Function.comp_def] using ht
end TypedSubstitution
namespace Ty
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {M T:Tm S}
lemma subst (h:Ty P Γ M T) {Δ:Ctx S}
    (hΔ:ValidContext P Δ) (σ:SubEnv S) (hσ:TypedSubstitution P Γ Δ σ):
    Ty P Δ (M.subst σ) (T.subst σ):=by
  induction h generalizing Δ σ with
  | ax h => exact sort_of_valid hΔ h
  | var h ih => exact hσ _ _ (.zero _ _)
  | weaken hM hA ihM ihA =>
      simpa only [Tm.sub_ren] using ihM hΔ (σ ∘ Nat.succ) hσ.tail
  | product hA hB hr ihA ihB =>
      have hA':=ihA hΔ σ hσ
      exact .product hA' (ihB (.cons hΔ hA') _ (hσ.lift hA')) hr
  | @abstraction l Γ A b B s hb hprod ihb ihprod =>
      have hprod':=ihprod hΔ σ hσ
      obtain ⟨t,hA'⟩:=hprod'.product_domain _ _ _ rfl
      exact .abstraction (ihb (.cons hΔ hA') _ (hσ.lift hA')) hprod'
  | application hf ha ihf iha =>
      simpa only [Tm.subst,Tm.instSub] using
        (Ty.application (ihf hΔ σ hσ) (iha hΔ σ hσ))
  | conversion hM hB hconv ihM ihB =>
      exact .conversion (ihM hΔ σ hσ) (ihB hΔ σ hσ) (hconv.subst σ)
end Ty
namespace Tm
variable {S:Type u}
@[simp] lemma sub_lift_single (M a:Tm S):
    (M.rename Nat.succ).subst (single a) = M:=by
  rw [sub_ren]
  exact sub_var M
end Tm
namespace Ty
variable {S:Type u} {P:Specification S}
lemma lookup {Γ:Ctx S} (hΓ:ValidContext P Γ)
    {n:Nat} {A:Tm S} (hn:Lookup Γ n A):Ty P Γ (.var n) A:=by
  induction hΓ generalizing n A with
  | nil => cases hn
  | cons hΓ hB ih =>
      cases hn with
      | zero => exact .var hB
      | succ _ hn => exact .weaken (ih hn) hB
end Ty
namespace TypedSubstitution
variable {S:Type u} {P:Specification S}
lemma weaken {Γ:Ctx S} {A:Tm S} {s:S}
    (hA:Ty P Γ A (.sort s)):
    TypedSubstitution P Γ (A :: Γ) (Tm.var ∘ Nat.succ):=by
  intro n B hn
  simpa only [Tm.sub_var_ren,Function.comp_apply,Tm.rename] using
    (Ty.weaken (Ty.lookup hA.valid hn) hA)
lemma single {Γ:Ctx S} {a A:Tm S} (ha:Ty P Γ a A):
    TypedSubstitution P (A :: Γ) Γ (Tm.single a):=by
  intro n B hn
  cases hn with
  | zero => simpa only [Tm.single,Tm.sub_lift_single] using ha
  | succ _ hn =>
      simpa only [Tm.single,Tm.sub_lift_single] using Ty.lookup ha.valid hn
end TypedSubstitution
namespace Ty
variable {S:Type u} {P:Specification S} {Γ Δ:Ctx S}
lemma rename {M A:Tm S} (h:Ty P Γ M A)
    (hΔ:ValidContext P Δ) (ρ:Nat -> Nat)
    (hρ:∀ n B,Lookup Γ n B -> Ty P Δ (.var (ρ n)) (B.rename ρ)):
    Ty P Δ (M.rename ρ) (A.rename ρ):=by
  have hσ:TypedSubstitution P Γ Δ (Tm.var ∘ ρ):=by
    intro n B hn
    simpa only [Tm.sub_var_ren,Function.comp_apply] using hρ n B hn
  simpa only [Tm.sub_var_ren] using h.subst hΔ (Tm.var ∘ ρ) hσ
lemma instantiate {A b B a:Tm S}
    (hb:Ty P (A :: Γ) b B) (ha:Ty P Γ a A):
    Ty P Γ (b.instantiate a) (B.instantiate a):=
  hb.subst ha.valid _ (TypedSubstitution.single ha)
lemma weaken_under {A D b B:Tm S} {s t:S}
    (hb:Ty P (A :: Γ) b B) (hA:Ty P Γ A (.sort s))
    (hD:Ty P Γ D (.sort t)):
    Ty P (A.rename Nat.succ :: D :: Γ)
      (b.rename (Tm.liftRen Nat.succ)) (B.rename (Tm.liftRen Nat.succ)):=by
  have hA':Ty P (D :: Γ) (A.subst (Tm.var ∘ Nat.succ)) (.sort s):=by
    simpa only [Tm.sub_var_ren,Tm.rename] using Ty.weaken hA hD
  have hσ:=(TypedSubstitution.weaken hD).lift hA'
  have h:=hb.subst (.cons (.cons hD.valid hD) hA') _ hσ
  have heq:Tm.liftSub (Tm.var ∘ Nat.succ:SubEnv S) =
      Tm.var ∘ Tm.liftRen Nat.succ:=by
    funext n
    cases n <;> rfl
  simpa only [heq,Tm.sub_var_ren] using h
lemma context_head_conversion {A A' b B:Tm S} {s t:S}
    (hb:Ty P (A :: Γ) b B) (hA:Ty P Γ A (.sort s))
    (hA':Ty P Γ A' (.sort t)) (hc:Converts A A'):
    Ty P (A' :: Γ) b B:=by
  have hσ:TypedSubstitution P (A :: Γ) (A' :: Γ) Tm.var:=by
    intro n D hn
    rw [Tm.sub_var]
    cases hn with
    | zero =>
        exact .conversion (.var hA') (.weaken hA hA')
          (.symm _ _ (hc.rename Nat.succ))
    | succ _ hn => exact .weaken (lookup hA.valid hn) hA'
  simpa only [Tm.sub_var] using hb.subst (.cons hA'.valid hA') _ hσ
end Ty
def Normal {S:Type u} (M:Tm S):Prop:=∀ N,¬ Beta M N
namespace Normal
section
variable {S:Type u} {M N:Tm S}
lemma reduces_eq (hM:Normal M) (h:Reduces M N):M = N:=by
  induction h with
  | refl => rfl
  | @tail N N' _ h ih => exact False.elim (hM N' (ih ▸ h))
lemma eq_of_converts (hM:Normal M) (hN:Normal N) (h:Converts M N):M = N:=by
  obtain ⟨K,hMK,hNK⟩:=h.join
  exact (hM.reduces_eq hMK).trans (hN.reduces_eq hNK).symm
end
variable {S:Type u}
lemma sort (s:S):Normal (.sort s:Tm S):=by intro N h; cases h
end Normal
namespace Ty
variable {S:Type u} {P:Specification S}
def Generation (P:Specification S) (Γ:Ctx S)
    (M T:Tm S):Prop:=
  match M with
  | .var n => ∃ A,Lookup Γ n A /\ Converts T A
  | .sort s => ∃ t,P.sortAxioms s t /\ Converts T (.sort t)
  | .app l f a => ∃ A B,Ty P Γ f (.pi l A B) /\ Ty P Γ a A /\
      Converts T (B.instantiate a)
  | .lam l A b => ∃ B s,Ty P (A :: Γ) b B /\
      Ty P Γ (.pi l A B) (.sort s) /\ Converts T (.pi l A B)
  | .pi _l A B => ∃ s₁ s₂ s₃,Ty P Γ A (.sort s₁) /\
      Ty P (A :: Γ) B (.sort s₂) /\ P.rule s₁ s₂ s₃ /\
      Converts T (.sort s₃)
lemma generation {Γ:Ctx S} {M T:Tm S}
    (h:Ty P Γ M T):Generation P Γ M T:=by
  induction h with
  | ax h => exact ⟨_,h,.refl _⟩
  | var h ih => exact ⟨_,.zero _ _,.refl _⟩
  | @weaken Γ M T D s hM hD ihM ihD =>
      cases M with
      | var n =>
          obtain ⟨A,hA,hc⟩:=ihM
          exact ⟨_,.succ D hA,hc.rename Nat.succ⟩
      | sort t =>
          obtain ⟨t',ht,hc⟩:=ihM
          exact ⟨t',ht,hc.rename Nat.succ⟩
      | app l f a =>
          obtain ⟨A,B,hf,ha,hc⟩:=ihM
          refine ⟨_,_,.weaken hf hD,.weaken ha hD,?_⟩
          simpa only [Tm.instRen] using hc.rename Nat.succ
      | lam l A b =>
          obtain ⟨B,t,hb,hPi,hc⟩:=ihM
          obtain ⟨r,hA⟩:=hPi.product_domain _ _ _ rfl
          exact ⟨_,t,hb.weaken_under hA hD,.weaken hPi hD,
            hc.rename Nat.succ⟩
      | pi l A B =>
          obtain ⟨t₁,t₂,t₃,hA,hB,hr,hc⟩:=ihM
          exact ⟨t₁,t₂,t₃,.weaken hA hD,hB.weaken_under hA hD,
            hr,hc.rename Nat.succ⟩
  | product hA hB hr ihA ihB => exact ⟨_,_,_,hA,hB,hr,.refl _⟩
  | abstraction hb hPi ihb ihPi => exact ⟨_,_,hb,hPi,.refl _⟩
  | application hf ha ihf iha => exact ⟨_,_,hf,ha,.refl _⟩
  | @conversion Γ M A B s hM hB hc ihM ihB =>
      cases M with
      | var n =>
          obtain ⟨D,hD,hd⟩:=ihM
          exact ⟨D,hD,.trans _ _ _ (.symm _ _ hc) hd⟩
      | sort t =>
          obtain ⟨r,hr,hd⟩:=ihM
          exact ⟨r,hr,.trans _ _ _ (.symm _ _ hc) hd⟩
      | app l f a =>
          obtain ⟨D,E,hf,ha,hd⟩:=ihM
          exact ⟨D,E,hf,ha,.trans _ _ _ (.symm _ _ hc) hd⟩
      | lam l D b =>
          obtain ⟨E,r,hb,hPi,hd⟩:=ihM
          exact ⟨E,r,hb,hPi,.trans _ _ _ (.symm _ _ hc) hd⟩
      | pi l D E =>
          obtain ⟨r₁,r₂,r₃,hD,hE,hr,hd⟩:=ihM
          exact ⟨r₁,r₂,r₃,hD,hE,hr,.trans _ _ _ (.symm _ _ hc) hd⟩
lemma generation_pi {l:Label} {Γ:Ctx S} {A B T:Tm S}
    (h:Ty P Γ (.pi l A B) T):
    ∃ s₁ s₂ s₃,Ty P Γ A (.sort s₁) /\
      Ty P (A :: Γ) B (.sort s₂) /\ P.rule s₁ s₂ s₃ /\
      Converts T (.sort s₃):=h.generation
lemma generation_lam {l:Label} {Γ:Ctx S} {A b T:Tm S}
    (h:Ty P Γ (.lam l A b) T):
    ∃ B s,Ty P (A :: Γ) b B /\ Ty P Γ (.pi l A B) (.sort s) /\
      Converts T (.pi l A B):=h.generation
lemma generation_app {l:Label} {Γ:Ctx S} {f a T:Tm S}
    (h:Ty P Γ (.app l f a) T):
    ∃ A B,Ty P Γ f (.pi l A B) /\ Ty P Γ a A /\
      Converts T (B.instantiate a):=h.generation
lemma regularity_aux {Γ:Ctx S} {M A:Tm S} (h:Ty P Γ M A):
    (∃ s,A = .sort s /\ (match M with | .pi .. | .sort _ => True | _ => False)) ∨ (∃ s,Ty P Γ A (.sort s)):=by
  induction h with
  | ax h => exact .inl ⟨_,rfl,trivial⟩
  | var h ih => exact .inr ⟨_,.weaken h h⟩
  | @weaken Γ M T D s hM hD ihM ihD =>
      obtain ⟨s,rfl,hm⟩ | ⟨s,hA⟩:=ihM
      . exact .inl ⟨s,rfl,by cases M <;> exact hm⟩
      . exact .inr ⟨s,.weaken hA hD⟩
  | product hA hB hr ihA ihB => exact .inl ⟨_,rfl,trivial⟩
  | abstraction hb hPi ihb ihPi => exact .inr ⟨_,hPi⟩
  | application hf ha ihf iha =>
      obtain ⟨s,heq,_⟩ | ⟨s,hPi⟩:=ihf
      . cases heq
      . obtain ⟨s₁,s₂,s₃,hA,hB,hr,hc⟩:=hPi.generation_pi
        exact .inr ⟨s₂,hB.instantiate ha⟩
  | conversion hM hA hc ihM ihA => exact .inr ⟨_,hA⟩
lemma regularity {Γ:Ctx S} {M A:Tm S} (h:Ty P Γ M A):
    (∃ s,A = .sort s) ∨ ∃ s,Ty P Γ A (.sort s):=
  h.regularity_aux.imp (fun ⟨s,he,_⟩ => ⟨s,he⟩) id
end Ty
namespace Converts
variable {S:Type u}
lemma pi {l:Label} {A A' B B':Tm S} (hA:Converts A A') (hB:Converts B B'):
    Converts (.pi l A B) (.pi l A' B'):=by
  exact .trans _ _ _
    (hA.action (r:=Relation.EqvGen Beta) (fun D => Tm.pi l D B) (fun e => .rel _ _ (.pi_domain e)))
    (hB.action (r:=Relation.EqvGen Beta) (Tm.pi l A') (fun e => .rel _ _ (.pi_body e)))
lemma sort_inj {s t:S} (h:Converts (Tm.sort s) (.sort t)):s = t:=
  Tm.sort.inj ((Normal.sort s).eq_of_converts (Normal.sort t) h)
lemma instantiate_right {a a':Tm S} (h:Converts a a') (B:Tm S):
    Converts (B.instantiate a) (B.instantiate a'):=
  h.action (r:=Relation.EqvGen Beta) B.instantiate fun step =>
    (Parallel.instantiate (Parallel.refl B) (Parallel.of_beta step)).reduces.converts
end Converts
namespace Ty
variable {S:Type u} {P:Specification S}
lemma application_type_sorted {l:Label} {Γ:Ctx S} {f a T:Tm S}
    (h:Ty P Γ (.app l f a) T):∃ s,Ty P Γ T (.sort s):=
  h.regularity_aux.resolve_left fun ⟨_,_,hf⟩ => hf
lemma abstraction_type_sorted {l:Label} {Γ:Ctx S} {A b T:Tm S}
    (h:Ty P Γ (.lam l A b) T):∃ s,Ty P Γ T (.sort s):=
  h.regularity_aux.resolve_left fun ⟨_,_,hf⟩ => hf
lemma conversion_from_sort {Γ:Ctx S} {M T:Tm S} {s:S}
    (h:Ty P Γ M (.sort s))
    (hT:(∃ t,T = .sort t) ∨ ∃ t,Ty P Γ T (.sort t))
    (hc:Converts T (.sort s)):Ty P Γ M T:=by
  obtain ⟨t,rfl⟩ | ⟨t,ht⟩:=hT
  . have heq:=hc.sort_inj
    subst t
    exact h
  . exact .conversion h ht (.symm _ _ hc)
lemma subject_reduction {Γ:Ctx S} {M N T:Tm S}
    (h:Ty P Γ M T) (hr:Beta M N):Ty P Γ N T:=by
  induction hr generalizing Γ T with
  | head l A b a =>
      obtain ⟨r,hT⟩:=h.application_type_sorted
      obtain ⟨D,E,hf,ha,hc⟩:=h.generation_app
      obtain ⟨B,s,hb,hPi,hp⟩:=hf.generation_lam
      obtain ⟨_,hDA,hEB⟩:=hp.product_compatibility
      obtain ⟨t,hA⟩:=hPi.product_domain l A B rfl
      have haA:=Ty.conversion ha hA hDA
      have hresult:=hb.instantiate haA
      exact .conversion hresult hT (.trans _ _ _
        (.symm _ _ (hEB.subst (Tm.single a))) (.symm _ _ hc))
  | app_left hr ih =>
      obtain ⟨r,hT⟩:=h.application_type_sorted
      obtain ⟨A,B,hf,ha,hc⟩:=h.generation_app
      exact .conversion (.application (ih hf) ha) hT (.symm _ _ hc)
  | @app_right l f a a' hr ih =>
      obtain ⟨r,hT⟩:=h.application_type_sorted
      obtain ⟨A,B,hf,ha,hc⟩:=h.generation_app
      exact .conversion (.application hf (ih ha)) hT (.trans _ _ _
        (.symm _ _ ((show Converts a a' from .rel _ _ hr).instantiate_right B)) (.symm _ _ hc))
  | @lam_domain l A A' b hr ih =>
      obtain ⟨r,hT⟩:=h.abstraction_type_sorted
      obtain ⟨B,s,hb,hPi,hc⟩:=h.generation_lam
      obtain ⟨s₁,s₂,s₃,hA,hB,hrule,hs⟩:=hPi.generation_pi
      have hA':=ih hA
      have heq:Converts A A':=.rel _ _ hr
      have hb':=hb.context_head_conversion hA hA' heq
      have hB':=hB.context_head_conversion hA hA' heq
      have hp':=Ty.product (l:=l) hA' hB' hrule
      exact .conversion (.abstraction hb' hp') hT (.trans _ _ _
        (.symm _ _ (heq.pi (.refl B))) (.symm _ _ hc))
  | lam_body hr ih =>
      obtain ⟨r,hT⟩:=h.abstraction_type_sorted
      obtain ⟨B,s,hb,hPi,hc⟩:=h.generation_lam
      exact .conversion (.abstraction (ih hb) hPi) hT (.symm _ _ hc)
  | pi_domain hr ih =>
      obtain ⟨s₁,s₂,s₃,hA,hB,hrule,hc⟩:=h.generation_pi
      have hA':=ih hA
      have hB':=hB.context_head_conversion hA hA' (.rel _ _ hr)
      exact (Ty.product hA' hB' hrule).conversion_from_sort h.regularity hc
  | pi_body hr ih =>
      obtain ⟨s₁,s₂,s₃,hA,hB,hrule,hc⟩:=h.generation_pi
      exact (Ty.product hA (ih hB) hrule).conversion_from_sort h.regularity hc
end Ty
namespace Converts
variable {S:Type u} {M N:Tm S}
lemma erase (h:Converts M N):S_wpc_barendregt_geuvers_klop.Converts M.erase N.erase:=
  h.action (r:=Relation.EqvGen S_wpc_barendregt_geuvers_klop.Beta) Tm.erase (fun step => .rel _ _ step.erase)
end Converts
namespace Ty
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {M A:Tm S}
lemma erase (h:Ty P Γ M A):
    S_wpc_barendregt_geuvers_klop.HasType P (Γ.map Tm.erase) M.erase A.erase:=by
  induction h with
  | ax h => exact .ax h
  | var h ih => simpa only [List.map_cons,Tm.erase,Tm.erase_ren] using
      S_wpc_barendregt_geuvers_klop.HasType.var ih
  | weaken h hA ih ihA =>
      simpa only [List.map_cons,Tm.erase_ren] using S_wpc_barendregt_geuvers_klop.HasType.weaken ih ihA
  | product hA hB hr ihA ihB => exact .product ihA ihB hr
  | abstraction hb hPi ihb ihPi => exact .abstraction ihb ihPi
  | application hf ha ihf iha =>
      simpa only [Tm.erase,Tm.erase_instantiate] using S_wpc_barendregt_geuvers_klop.HasType.application ihf iha
  | conversion h hA hc ih ihA => exact .conversion ih ihA hc.erase
end Ty
def modeCons (m:Mode) (γ:Modes):Modes
  | 0 => m
  | n+1 => γ n
inductive Moded {S:Type u}:(Modes) -> Tm S -> Mode -> Prop
  | var {γ} (n):Moded γ (.var n) (γ n)
  | sort {γ} (s):Moded γ (.sort s) .data
  | app {γ l f a}:Moded γ f l.result -> Moded γ a l.domain ->
      Moded γ (.app l f a) l.result
  | lam {γ l A b}:Moded γ A .data -> Moded (modeCons l.domain γ) b l.result ->
      Moded γ (.lam l A b) l.result
  | pi {γ l A B}:Moded γ A .data -> Moded (modeCons l.domain γ) B .data ->
      Moded γ (.pi l A B) .data
namespace Moded
variable {S:Type u} {γ δ:Modes} {M:Tm S} {m:Mode}
lemma action (Q:(Modes) -> Tm S -> Mode -> Prop)
    (sound:∀ {δ t i},Q δ t i -> Moded δ t i)
    (zero:∀ δ i,Q (modeCons i δ) (.var 0) i)
    (wk:∀ {δ t m} i,Q δ t m -> Q (modeCons i δ) (t.rename Nat.succ) m)
    (h:Moded γ M m) (σ:SubEnv S) (e:∀ n,Q δ (σ n) (γ n)):
    Moded δ (M.subst σ) m:=by
  have lift {γ δ} {σ:SubEnv S} (e:∀ n,Q δ (σ n) (γ n)) (i:Mode):
      ∀ n,Q (modeCons i δ) (Tm.liftSub σ n) (modeCons i γ n)
    | 0 => zero δ i
    | n+1 => wk i (e n)
  induction h generalizing δ σ with
  | var n => exact sound (e n)
  | sort s => exact .sort s
  | app _ _ f a => exact .app (f _ e) (a _ e)
  | lam _ _ A b => exact .lam (A _ e) (b _ (lift e _))
  | pi _ _ A B => exact .pi (A _ e) (B _ (lift e _))
lemma rename (h:Moded γ M m) (ρ:Nat -> Nat) (hρ:∀ n,δ (ρ n) = γ n):
    Moded δ (M.rename ρ) m:=by
  rw [← Tm.sub_var_ren]
  apply action (fun d t i => ∃ n,t = .var n /\ d n = i) _ _ _ h
  . exact fun n => ⟨ρ n,rfl,hρ n⟩
  . rintro _ _ _ ⟨n,rfl,rfl⟩; exact .var n
  . exact fun _ _ => ⟨0,rfl,rfl⟩
  . rintro _ _ _ _ ⟨n,rfl,rfl⟩; exact ⟨n+1,rfl,rfl⟩
lemma subst (h:Moded γ M m) (σ:SubEnv S)
    (hσ:∀ n,Moded δ (σ n) (γ n)):Moded δ (M.subst σ) m:=
  action Moded id (fun _ _ => .var 0) (fun _ p => p.rename Nat.succ (fun _ => rfl)) h σ hσ
lemma instantiate {i:Mode} {b a:Tm S}
    (hb:Moded (modeCons i γ) b m) (ha:Moded γ a i):
    Moded γ (b.instantiate a) m:=by
  apply hb.subst
  intro n
  cases n with
  | zero => exact ha
  | succ n => exact .var n
lemma beta {N:Tm S} (h:Moded γ M m) (hr:Beta M N):Moded γ N m:=by
  induction hr generalizing γ m with
  | head l A b a =>
      cases h with
      | app hf ha => cases hf with
        | lam hA hb => exact hb.instantiate ha
  | app_left hr ih => cases h with | app hf ha => exact .app (ih hf) ha
  | app_right hr ih => cases h with | app hf ha => exact .app hf (ih ha)
  | lam_domain hr ih => cases h with | lam hA hb => exact .lam (ih hA) hb
  | lam_body hr ih => cases h with | lam hA hb => exact .lam hA (ih hb)
  | pi_domain hr ih => cases h with | pi hA hB => exact .pi (ih hA) hB
  | pi_body hr ih => cases h with | pi hA hB => exact .pi hA (ih hB)
lemma reduces {N:Tm S} (h:Moded γ M m) (hr:Reduces M N):Moded γ N m:=by
  induction hr with
  | refl => exact h
  | tail _ hr ih => exact ih.beta hr
end Moded
namespace Ty
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {M T:Tm S}
lemma lift_erased_step (h:Ty P Γ M T) {N:S_wpc_barendregt_geuvers_klop.Expr S}
    (hr:S_wpc_barendregt_geuvers_klop.Beta M.erase N):
    ∃ M',Beta M M' /\ M'.erase = N:=by
  induction M generalizing Γ T N with
  | var n => cases hr
  | sort s => cases hr
  | app l f a ihf iha =>
      obtain ⟨A,B,hf,ha,_⟩:=h.generation_app
      change S_wpc_barendregt_geuvers_klop.Beta (.app f.erase a.erase) N at hr
      generalize he:f.erase = F at hr
      cases hr with
      | head D b _ =>
        cases f <;> cases he
        rename_i k C c
        obtain ⟨_,_,_,_,hc⟩:=hf.generation_lam
        cases hc.product_compatibility.1
        exact ⟨_,.head _ C c a,Tm.erase_instantiate ..⟩
      | app_left hstep =>
        obtain ⟨g,hg,he'⟩:=ihf hf (he ▸ hstep)
        exact ⟨.app l g a,.app_left hg,by simp only [Tm.erase,he']⟩
      | app_right hstep =>
        obtain ⟨b,hb,he'⟩:=iha ha hstep
        exact ⟨.app l f b,.app_right hb,by simp only [Tm.erase,he,he']⟩
  | lam l A b ihA ihb =>
      obtain ⟨B,_,hb,hPi,_⟩:=h.generation_lam
      obtain ⟨s,hA⟩:=hPi.product_domain _ _ _ rfl
      cases hr with
      | lam_domain hstep =>
          obtain ⟨D,hD,he⟩:=ihA hA hstep
          exact ⟨.lam l D b,.lam_domain hD,by simp only [Tm.erase,he]⟩
      | lam_body hstep =>
          obtain ⟨e,he,herase⟩:=ihb hb hstep
          exact ⟨.lam l A e,.lam_body he,by simp only [Tm.erase,herase]⟩
  | pi l A B ihA ihB =>
      obtain ⟨_,_,_,hA,hB,_,_⟩:=h.generation_pi
      cases hr with
      | pi_domain hstep =>
          obtain ⟨D,hD,he⟩:=ihA hA hstep
          exact ⟨.pi l D B,.pi_domain hD,by simp only [Tm.erase,he]⟩
      | pi_body hstep =>
          obtain ⟨E,hE,he⟩:=ihB hB hstep
          exact ⟨.pi l A E,.pi_body hE,by simp only [Tm.erase,he]⟩
lemma lift_erased_reduces (h:Ty P Γ M T) {N:S_wpc_barendregt_geuvers_klop.Expr S}
    (hr:S_wpc_barendregt_geuvers_klop.Reduces M.erase N):
    ∃ M',Reduces M M' /\ M'.erase = N /\ Ty P Γ M' T:=by
  induction hr with
  | refl => exact ⟨M,.refl,rfl,h⟩
  | tail hred hstep ih =>
      obtain ⟨M',hMM',he,ht⟩:=ih
      obtain ⟨M'',hM'M'',he'⟩:=ht.lift_erased_step (he ▸ hstep)
      exact ⟨M'',hMM'.tail hM'M'',he',ht.subject_reduction hM'M''⟩
lemma normal_erasure_reduct (h:Ty P Γ M T) {γ:Modes} {m:Mode}
    (hm:Moded γ M m) (hw:S_wpc_barendregt_geuvers_klop.WeaklyNormalizing M.erase):
    ∃ M',Reduces M M' /\ Ty P Γ M' T /\ Moded γ M' m /\
      S_wpc_barendregt_geuvers_klop.Normal M'.erase:=by
  obtain ⟨N,hr,hn⟩:=hw
  obtain ⟨M',hMM',he,ht⟩:=h.lift_erased_reduces hr
  exact ⟨M',hMM',ht,hm.reduces hMM',he.symm ▸ hn⟩
end Ty
namespace Tm
variable {S:Type u}
inductive AllData:Tm S -> Prop
  | var (n):AllData (.var n)
  | sort (s):AllData (.sort s)
  | app {f a}:AllData f -> AllData a -> AllData (.app .dd f a)
  | lam {A b}:AllData A -> AllData b -> AllData (.lam .dd A b)
  | pi {A B}:AllData A -> AllData B -> AllData (.pi .dd A B)
namespace AllData
lemma rename {M:Tm S} (h:AllData M) (ρ:Nat -> Nat):AllData (M.rename ρ):=by
  induction h generalizing ρ with
  | var n => exact .var _
  | sort s => exact .sort s
  | app hf ha ihf iha => exact .app (ihf ρ) (iha ρ)
  | lam hA hb ihA ihb => exact .lam (ihA ρ) (ihb _)
  | pi hA hB ihA ihB => exact .pi (ihA ρ) (ihB _)
end AllData
inductive Positive:Tm S -> Prop
  | terminal {T}:AllData T -> Positive T
  | step (D) {E}:Positive E -> Positive (.pi .dp D E)
namespace Positive
lemma rename {M:Tm S} (h:Positive M) (ρ:Nat -> Nat):Positive (M.rename ρ):=by
  induction h generalizing ρ with
  | terminal h => exact .terminal (h.rename ρ)
  | step D h ih => exact .step _ (ih _)
lemma not_pp {A B:Tm S}:¬ Positive (.pi .pp A B):=by
  intro h
  cases h with
  | terminal h => cases h
lemma dp_body {A B:Tm S} (h:Positive (.pi .dp A B)):Positive B:=by
  cases h with
  | terminal h => cases h
  | step A h => exact h
end Positive
def Target (T:Tm S):Prop:=Positive T /\ S_wpc_barendregt_geuvers_klop.Normal T.erase
namespace Target
lemma rename {T:Tm S} (h:Target T) (ρ:Nat -> Nat):Target (T.rename ρ):=
  ⟨h.1.rename ρ,by simpa only [erase_ren] using h.2.rename ρ⟩
lemma normal {T:Tm S} (h:Target T):Normal T:=
  fun N hN => h.2 N.erase hN.erase
lemma product {l:Label} {A B T:Tm S} (h:Target T)
    (hl:l.result = .proof) (hc:Converts (.pi l A B) T):
    l = .dp /\ ∃ D E,T = .pi .dp D E /\ Target E /\ Converts A D /\ Converts B E:=by
  obtain ⟨N,hPi,hT⟩:=hc.join
  obtain ⟨D,E,hDE,hA,hB⟩:=hPi.pi_inv
  have he:T = .pi l D E:=(h.normal.reduces_eq hT).trans hDE
  subst T
  cases l with
  | dd => cases hl
  | pp => exact False.elim (Positive.not_pp h.1)
  | dp =>
      exact ⟨rfl,D,E,rfl,⟨h.1.dp_body,h.2.pi_body⟩,hA.converts,hB.converts⟩
end Target
end Tm
namespace Moded
variable {S:Type u} {γ:Modes} {m:Mode}
lemma var_inv {n} (h:Moded (S:=S) γ (.var n) m):γ n = m:=by
  cases h; rfl
lemma app_inv {l f a} (h:Moded (S:=S) γ (.app l f a) m):
    l.result = m /\ Moded γ f l.result /\ Moded γ a l.domain:=by
  cases h; exact ⟨rfl,‹_›,‹_›⟩
lemma lam_inv {l A b} (h:Moded (S:=S) γ (.lam l A b) m):
    l.result = m /\ Moded γ A .data /\ Moded (modeCons l.domain γ) b l.result:=by
  cases h; exact ⟨rfl,‹_›,‹_›⟩
end Moded
def ProofContext {S:Type u} (Γ:Ctx S) (γ:Modes):Prop:=
  ∀ n A,Lookup Γ n A -> γ n = .proof ->
    ∃ R F,A = .pi .pp R F /\ R.Target
namespace ProofContext
variable {S:Type u} {Γ:Ctx S} {γ:Modes}
lemma data_cons (h:ProofContext Γ γ) (D:Tm S):
    ProofContext (D :: Γ) (modeCons .data γ):=by
  intro n A hn hm
  cases hn with
  | zero => cases hm
  | succ D hn =>
      obtain ⟨R,F,rfl,hR⟩:=h _ _ hn hm
      exact ⟨R.rename Nat.succ,F.rename (Tm.liftRen Nat.succ),rfl,hR.rename _⟩
end ProofContext
lemma normal_converter {S:Type u} {P:Specification S}
    {Γ:Ctx S} {γ:Modes} {M T:Tm S}
    (hΓ:ProofContext Γ γ) (h:Ty P Γ M T) (hm:Moded γ M .proof)
    (hn:S_wpc_barendregt_geuvers_klop.Normal M.erase):
    ((∃ n,M = .var n) ∨ ∃ l A b,M = .lam l A b) /\ ∀ U,Converts T U -> ¬ U.Target:=by
  induction M generalizing Γ γ T with
  | sort s => cases hm
  | pi l A B => cases hm
  | var n =>
    obtain ⟨A,hv,hc⟩:=h.generation
    obtain ⟨R,F,rfl,_⟩:=hΓ n A hv hm.var_inv
    refine ⟨.inl ⟨n,rfl⟩,fun U hTU ht => ?_⟩
    cases (ht.product rfl (.trans _ _ _ (.symm _ _ hc) hTU)).1
  | lam l A b _ ih =>
    refine ⟨.inr ⟨_,_,_,rfl⟩,fun U hTU ht => ?_⟩
    obtain ⟨B,_,hb,hp,hc⟩:=h.generation_lam
    obtain ⟨hl,_,hm'⟩:=hm.lam_inv
    obtain ⟨rfl,D,E,rfl,hE,hAD,hBE⟩:=ht.product hl (.trans _ _ _ (.symm _ _ hc) hTU)
    exact (ih (hΓ.data_cons A) hb hm' hn.lam_body).2 E hBE hE
  | app l f a ihf iha =>
    exfalso
    obtain ⟨D,E,hf,ha,_⟩:=h.generation_app
    obtain ⟨hl,hmf,hma⟩:=hm.app_inv
    have hf':Moded γ f .proof:=hl ▸ hmf
    obtain ⟨n,rfl⟩ | ⟨k,A,b,rfl⟩:=(ihf hΓ hf hf' hn.app_left).1
    . obtain ⟨A,hv,hc⟩:=hf.generation
      obtain ⟨R,F,rfl,hR⟩:=hΓ n A hv hf'.var_inv
      obtain ⟨rfl,hd,_⟩:=hc.product_compatibility
      exact (iha hΓ ha hma hn.app_right).2 R hd hR
    . exact hn _ (.head A.erase b.erase a.erase)
lemma no_proof_at_target {S:Type u} {P:Specification S}
    (hw:SystemWeaklyNormalizing P) {Γ:Ctx S} {γ:Modes} {M T:Tm S}
    (hΓ:ProofContext Γ γ) (hT:T.Target) (h:Ty P Γ M T)
    (hm:Moded γ M .proof):False:=by
  obtain ⟨M',_,ht,hmode,hnorm⟩:=h.normal_erasure_reduct hm (h.erase.weaklyNormalizing hw)
  exact (normal_converter hΓ ht hmode hnorm).2 T (.refl _) hT
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop
universe u
def Profile {S:Type u} (P:Specification S) (Γ:List (Expr S))
    (T:Expr S):Set S:={s | HasType P Γ T.normalForm (.sort s)}
def AxProfile {S:Type u} (P:Specification S) (s:S):Set S:=
  {t | P.sortAxioms s t}
def OutProfile {S:Type u} (P:Specification S) (I J:Set S):Set S:=
  {c | ∃ a ∈ I,∃ b ∈ J,P.rule a b c}
def FeasibleProfile {S:Type u} (P:Specification S) (I:Set S):Prop:=
  I.Nonempty /\ ∃ Γ T,ValidContext P Γ /\ Normal T /\ Profile P Γ T = I
structure ProfileTriple {S:Type u} (P:Specification S) (I J K:Set S):Prop where
  domain:FeasibleProfile P I
  codomain:FeasibleProfile P J
  product:FeasibleProfile P K
  output:K = OutProfile P I J
inductive PrimaryEdge {S:Type u} (P:Specification S):
    Set S -> Set S -> Bool -> Prop
  | inclusion {I J}:FeasibleProfile P I -> FeasibleProfile P J ->
      J ⊂ I -> PrimaryEdge P I J false
  | domain {I J K}:ProfileTriple P I J K -> PrimaryEdge P I K true
  | codomain {I J K}:ProfileTriple P I J K -> PrimaryEdge P J K false
inductive SignedPath {V:Type*} (E:V -> V -> Bool -> Prop):V -> V -> Bool -> Prop
  | nil (v):SignedPath E v v false
  | cons {u v w p q}:E u v p -> SignedPath E v w q ->
      SignedPath E u w (Bool.xor p q)
def Reach {V:Type*} (E:V -> V -> Bool -> Prop) (v w:V):Prop:=
  ∃ b,SignedPath E v w b
def PositivePath {V:Type*} (E:V -> V -> Bool -> Prop):V -> V -> Prop:=
  Relation.ReflTransGen (fun v w => E v w false)
def IsComponent {V:Type*} (E:V -> V -> Bool -> Prop) (C:Set V):Prop:=
  ∃ r ∈ C,∀ v,v ∈ C ↔ Reach E r v /\ Reach E v r
namespace SignedPath
variable {V:Type*} {E:V -> V -> Bool -> Prop}
lemma singleton {v w:V} {p:Bool} (h:E v w p):SignedPath E v w p:=by
  simpa only [Bool.xor_false] using SignedPath.cons h (.nil w)
lemma append {v w z:V} {p q:Bool}
    (h:SignedPath E v w p) (k:SignedPath E w z q):
    SignedPath E v z (Bool.xor p q):=by
  induction h with
  | nil v => simpa using k
  | cons he ht ih => simpa only [Bool.xor_assoc] using SignedPath.cons he (ih k)
end SignedPath
namespace Reach
variable {V:Type*} {E:V -> V -> Bool -> Prop} {v w z:V}
lemma refl (v:V):Reach E v v:=⟨false,.nil v⟩
lemma trans (h:Reach E v w) (k:Reach E w z):Reach E v z:=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨q,hq⟩:=k
  exact ⟨_,hp.append hq⟩
lemma single {p:Bool} (h:E v w p):Reach E v w:=⟨p,.singleton h⟩
end Reach
namespace IsComponent
variable {V:Type*} {E:V -> V -> Bool -> Prop} {C:Set V} {v w z:V}
lemma connected (h:IsComponent E C) (hv:v ∈ C) (hw:w ∈ C):Reach E v w:=by
  obtain ⟨r,hr,hc⟩:=h
  exact ((hc v).1 hv).2.trans ((hc w).1 hw).1
lemma between (h:IsComponent E C) (hv:v ∈ C) (hw:w ∈ C)
    (hvz:Reach E v z) (hzw:Reach E z w):z ∈ C:=by
  obtain ⟨r,hr,hc⟩:=h
  exact (hc z).2 ⟨((hc v).1 hv).1.trans hvz,hzw.trans ((hc w).1 hw).2⟩
end IsComponent
def ObservationLayers {S:Type u} (P:Specification S) (C:ProfileSet S):
    ProfileSet S:={I | ∃ s,{s} ∈ C /\ (AxProfile P s).Nonempty /\
      PositivePath (PrimaryEdge P) (AxProfile P s) I}
inductive SecondaryEdge {S:Type u} (P:Specification S) (C:ProfileSet S):
    Set S -> Set S -> Bool -> Prop
  | positive {I J}:I ∈ ObservationLayers P C -> J ∈ ObservationLayers P C ->
      PrimaryEdge P I J false -> SecondaryEdge P C I J false
  | negative {I J K}:I ∈ ObservationLayers P C -> J ∈ ObservationLayers P C ->
      K ∈ ObservationLayers P C -> ProfileTriple P I J K ->
      SecondaryEdge P C I K true
def DirectLayer {S:Type u} (P:Specification S) (C:ProfileSet S)
    (I:Set S):Prop:=I ∈ ObservationLayers P C /\
      ∃ J ∈ C,∃ K ∈ C,ProfileTriple P I J K
def PlainLayer {S:Type u} (P:Specification S) (C:ProfileSet S)
    (I:Set S):Prop:=
  (∃ D,DirectLayer P C D /\ SignedPath (SecondaryEdge P C) I D false) /\
  (∃ D,DirectLayer P C D /\ SignedPath (SecondaryEdge P C) I D true)
def ForbiddenConfiguration {S:Type u} (P:Specification S) (C:ProfileSet S):Prop:=
  ∃ D:ProfileSet S,IsComponent (SecondaryEdge P C) D /\
    (∀ I ∈ D,PlainLayer P C I) /\
    (∃ I ∈ D,∃ K ∈ D,SecondaryEdge P C I K true) /\
    ∃ I J K s,ProfileTriple P I J K /\ J ∈ D /\ K ∈ D /\ {s} ∈ D /\
      (AxProfile P s).Nonempty /\ PositivePath (PrimaryEdge P) (AxProfile P s) I
end S_wpc_barendregt_geuvers_klop
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u
namespace Tm
variable {S:Type u}
def data (M:S_wpc_barendregt_geuvers_klop.Expr S):Tm S:=
  match M with
  | .var n => .var n
  | .sort s => .sort s
  | .app f a => .app .dd (data f) (data a)
  | .lam A b => .lam .dd (data A) (data b)
  | .pi A B => .pi .dd (data A) (data B)
@[simp] lemma erase_data (M:S_wpc_barendregt_geuvers_klop.Expr S):(Tm.data M).erase = M:=by
  induction M <;> simp_all [data,erase]
@[simp] lemma data_ren (M:S_wpc_barendregt_geuvers_klop.Expr S) (ρ:Nat -> Nat):
    (Tm.data (M.rename ρ)) = (Tm.data M).rename ρ:=by
  induction M generalizing ρ <;> simp_all [data,rename,S_wpc_barendregt_geuvers_klop.Expr.rename]
@[simp] lemma data_sub (M:S_wpc_barendregt_geuvers_klop.Expr S) (σ:Nat -> S_wpc_barendregt_geuvers_klop.Expr S):
    (Tm.data (M.subst σ)) = (Tm.data M).subst (data ∘ σ):=by
  have hl (σ:Nat -> S_wpc_barendregt_geuvers_klop.Expr S):
      data ∘ S_wpc_barendregt_geuvers_klop.Expr.liftSub σ = liftSub (data ∘ σ):=by
    funext n; cases n <;> simp [S_wpc_barendregt_geuvers_klop.Expr.liftSub,liftSub,data]
  induction M generalizing σ <;>
    simp_all only [data,subst,S_wpc_barendregt_geuvers_klop.Expr.subst,Function.comp_apply]
@[simp] lemma data_instantiate (b a:S_wpc_barendregt_geuvers_klop.Expr S):
    (Tm.data (b.instantiate a)) = (Tm.data b).instantiate (Tm.data a):=by
  have h:data ∘ S_wpc_barendregt_geuvers_klop.Expr.single a = single (Tm.data a):=by
    funext n; cases n <;> rfl
  simp only [S_wpc_barendregt_geuvers_klop.Expr.instantiate,data_sub,h,instantiate]
lemma data_allData (M:S_wpc_barendregt_geuvers_klop.Expr S):(Tm.data M).AllData:=by
  induction M with
  | var n => exact .var n
  | sort s => exact .sort s
  | app f a hf ha => exact .app hf ha
  | lam A b hA hb => exact .lam hA hb
  | pi A B hA hB => exact .pi hA hB
def arrow (l:Label) (A B:Tm S):Tm S:=.pi l A (B.rename Nat.succ)
def constLam (l:Label) (A b:Tm S):Tm S:=.lam l A (b.rename Nat.succ)
@[simp] lemma arrow_ren (l:Label) (A B:Tm S) (ρ:Nat -> Nat):
    (arrow l A B).rename ρ = arrow l (A.rename ρ) (B.rename ρ):=by
  simp only [arrow,rename,ren_comp]
  rfl
@[simp] lemma arrow_sub (l:Label) (A B:Tm S) (σ:SubEnv S):
    (arrow l A B).subst σ = arrow l (A.subst σ) (B.subst σ):=by
  simp only [arrow,subst,sub_ren,ren_sub]
  rfl
@[simp] lemma constLam_sub (l:Label) (A b:Tm S) (σ:SubEnv S):
    (constLam l A b).subst σ = constLam l (A.subst σ) (b.subst σ):=by
  simp only [constLam,subst,sub_ren,ren_sub]
  rfl
@[simp] lemma instRaise (M a:Tm S):(M.rename Nat.succ).instantiate a = M:=
  sub_lift_single M a
end Tm
namespace Beta
variable {S:Type u} {M N:S_wpc_barendregt_geuvers_klop.Expr S}
lemma data (h:S_wpc_barendregt_geuvers_klop.Beta M N):Beta (Tm.data M) (Tm.data N):=by
  induction h with
  | head A b a =>
      simpa only [Tm.data,Tm.data_instantiate] using
        (Beta.head .dd (Tm.data A) (Tm.data b) (Tm.data a))
  | app_left h ih => exact .app_left ih
  | app_right h ih => exact .app_right ih
  | lam_domain h ih => exact .lam_domain ih
  | lam_body h ih => exact .lam_body ih
  | pi_domain h ih => exact .pi_domain ih
  | pi_body h ih => exact .pi_body ih
end Beta
namespace Converts
variable {S:Type u} {M N:S_wpc_barendregt_geuvers_klop.Expr S}
lemma data (h:S_wpc_barendregt_geuvers_klop.Converts M N):Converts (Tm.data M) (Tm.data N):=by
  induction h with
  | rel a b h => exact .rel _ _ (Beta.data h)
  | refl a => exact .refl _
  | symm a b h ih => exact .symm _ _ ih
  | trans a b c h h' ih ih' => exact .trans _ _ _ ih ih'
end Converts
namespace Ty
variable {S:Type u} {P:Specification S}
lemma data {Γ:List (S_wpc_barendregt_geuvers_klop.Expr S)} {M A:S_wpc_barendregt_geuvers_klop.Expr S}
    (h:S_wpc_barendregt_geuvers_klop.HasType P Γ M A):Ty P (Γ.map Tm.data) (Tm.data M) (Tm.data A):=by
  induction h with
  | ax h => exact .ax h
  | var h ih => simpa only [List.map_cons,Tm.data,Tm.data_ren] using Ty.var ih
  | weaken h hA ih ihA =>
      simpa only [List.map_cons,Tm.data_ren] using Ty.weaken ih ihA
  | product hA hB hr ihA ihB => exact .product ihA ihB hr
  | abstraction hb hp ihb ihp => exact .abstraction ihb ihp
  | application hf ha ihf iha =>
      simpa only [Tm.data,Tm.data_instantiate] using Ty.application ihf iha
  | conversion h hA hc ih ihA => exact .conversion ih ihA (Converts.data hc)
variable {Γ:Ctx S} {A B M N:Tm S} {s t r:S} {l:Label}
lemma arrow (hA:Ty P Γ A (.sort s)) (hB:Ty P Γ B (.sort t))
    (hr:P.rule s t r):Ty P Γ (Tm.arrow l A B) (.sort r):=
  .product hA (.weaken hB hA) hr
lemma constLam (hM:Ty P Γ M B) (hA:Ty P Γ A (.sort s))
    (hPi:Ty P Γ (Tm.arrow l A B) (.sort r)):
    Ty P Γ (Tm.constLam l A M) (Tm.arrow l A B):=
  .abstraction (.weaken hM hA) hPi
lemma apply_arrow (hM:Ty P Γ M (Tm.arrow l A B)) (hN:Ty P Γ N A):
    Ty P Γ (.app l M N) B:=by
  simpa only [Tm.instRaise] using Ty.application hM hN
end Ty
namespace Moded
variable {S:Type u} {γ:Modes} {A B M:Tm S} {l:Label}
lemma raise {m:Mode} (h:Moded γ M m) (d:Mode):
    Moded (modeCons d γ) (M.rename Nat.succ) m:=
  h.rename _ (fun _ => rfl)
lemma arrow (hA:Moded γ A .data) (hB:Moded γ B .data):
    Moded γ (Tm.arrow l A B) .data:=.pi hA (hB.raise _)
lemma constLam (hA:Moded γ A .data) (hM:Moded γ M l.result):
    Moded γ (Tm.constLam l A M) l.result:=.lam hA (hM.raise _)
end Moded
def SortAt {S:Type u} (P:Specification S) (Γ:Ctx S)
    (A:Tm S) (I:Set S):Prop:=∀ s ∈ I,Ty P Γ A (.sort s)
namespace SortAt
variable {S:Type u} {P:Specification S} {Γ:Ctx S}
    {A B:Tm S} {I J K:Set S}
lemma mono (h:SortAt P Γ A I) (hJI:J ⊆ I):SortAt P Γ A J:=
  fun _ hs => h _ (hJI hs)
lemma arrow (hA:SortAt P Γ A I) (hB:SortAt P Γ B J) (l:Label)
    (hK:K ⊆ OutProfile P I J):SortAt P Γ (Tm.arrow l A B) K:=by
  intro r hr
  obtain ⟨s,hs,t,ht,hst⟩:=hK hr
  exact (hA s hs).arrow (hB t ht) hst
end SortAt
lemma positive_cancel {S:Type u} (l:Label) (D e t:Tm S):
    Beta (.app l (Tm.constLam l D t) e) t:=by
  simpa only [Tm.constLam,Tm.instRaise] using Beta.head l D (t.rename Nat.succ) e
end S_wpc_barendregt_geuvers_klop.Labelled
namespace S_wpc_barendregt_geuvers_klop
section
universe u
def HasWitness {S:Type u} (P:Specification S) (Γ:List (Expr S)) (I:Set S):Prop:=
  ∃ T e:Expr S,Normal T /\ (∀ s ∈ I,HasType P Γ T (.sort s)) /\ HasType P Γ e T
namespace Labelled
namespace ValidContext
variable {S:Type u} {P:Specification S} {Γ:List (S_wpc_barendregt_geuvers_klop.Expr S)}
lemma data (h:S_wpc_barendregt_geuvers_klop.ValidContext P Γ):ValidContext P (Γ.map Tm.data):=by
  induction h with
  | nil => exact .nil
  | cons hΓ hA ih => exact .cons ih (Ty.data hA)
end ValidContext
end Labelled
end
namespace SignedPath
variable {V:Type*} {E:V -> V -> Bool -> Prop}
lemma foldAlong {v w:V} {b a:Bool} (h:SignedPath E v w b)
    (F:V -> Bool -> Prop) (start:F v a)
    (step:∀ {x y p q},Reach E v x -> E x y p -> Reach E y w -> F x q -> F y (q ^^ p)):
    F w (a ^^ b):=by
  induction h generalizing a with
  | nil => simpa using start
  | cons e tail ih =>
    simpa only [Bool.xor_assoc] using ih (step (Reach.refl _) e ⟨_,tail⟩ start)
      (fun hx => step ((Reach.single e).trans hx))
lemma restrict {C:Set V} {v w:V} {p:Bool}
    (h:SignedPath E v w p) (hv:v ∈ C)
    (hi:∀ z,Reach E v z -> Reach E z w -> z ∈ C):
    SignedPath (fun x y p => E x y p /\ x ∈ C /\ y ∈ C) v w p:=by
  let D:=fun x y p => E x y p /\ x ∈ C /\ y ∈ C
  have out:=h.foldAlong (fun x p => x ∈ C /\ SignedPath D v x p) (a:=false) ⟨hv,.nil v⟩
    (fun hx he hy ⟨mx,acc⟩ => by
      have my:=hi _ (hx.trans (Reach.single he)) hy
      exact ⟨my,acc.append (.singleton ⟨he,mx,my⟩)⟩)
  simpa using out.2
end SignedPath
namespace IsComponent
variable {V:Type*} {E:V -> V -> Bool -> Prop} {C:Set V}
lemma all_parities (hC:IsComponent E C) {r v w:V}
    (hr:r ∈ C) (ho:SignedPath E r r true) (hv:v ∈ C) (hw:w ∈ C)
    (b:Bool):SignedPath E v w b:=by
  obtain ⟨p,hp⟩:=hC.connected hv hr
  obtain ⟨q,hq⟩:=hC.connected hr hw
  have h₀:=hp.append hq
  have h₁:=(hp.append ho).append hq
  cases p <;> cases q <;> cases b <;> first | exact h₀ | exact h₁
lemma restrict_path (hC:IsComponent E C) {v w:V} {b:Bool}
    (hv:v ∈ C) (hw:w ∈ C) (hp:SignedPath E v w b):
    SignedPath (fun x y p => E x y p /\ x ∈ C /\ y ∈ C) v w b:=
  hp.restrict hv (fun _ hz hzw => hC.between hv hw hz hzw)
lemma reverse_path (hC:IsComponent E C) {v w:V} {b:Bool}
    (hv:v ∈ C) (hw:w ∈ C) (hp:SignedPath E v w b):SignedPath E w v b:=by
  obtain ⟨q,hq⟩:=hC.connected hw hv
  have h:=(hq.append hp).append hq
  cases b <;> cases q <;> exact h
lemma return_parity (hC:IsComponent E C) {v w:V} {b:Bool}
    (hv:v ∈ C) (hw:w ∈ C) (hp:SignedPath E v w b)
    (_:¬ SignedPath E v v true):SignedPath E w v b:=hC.reverse_path hv hw hp
lemma negative_routes (hC:IsComponent E C) {J k:V}
    (hJ:J ∈ C) (hk:k ∈ C) (hJk:E J k false)
    (hn:∃ a ∈ C,∃ b ∈ C,E a b true):
    ∃ p ∈ C,∃ g ∈ C,E p g true /\ SignedPath E k p true /\
      SignedPath E p k true /\ SignedPath E g J false:=by
  obtain ⟨a,ha,b,hb,he⟩:=hn
  obtain ⟨q,walk⟩:=hC.connected hb hk
  let F:=fun x (_:Bool) => ∃ p ∈ C,∃ g ∈ C,E p g true /\ SignedPath E g x false
  have route:=walk.foldAlong F (a:=false) ⟨a,ha,b,hb,he,.nil _⟩ (by
    intro x y sign _ hx edge hy acc
    cases sign with
    | false => obtain ⟨p,hp,g,hg,he,path⟩:=acc; exact ⟨p,hp,g,hg,he,path.append (.singleton edge)⟩
    | true => exact ⟨x,hC.between hb hk hx ((Reach.single edge).trans hy),y,
        hC.between hb hk (hx.trans (Reach.single edge)) hy,edge,.nil _⟩)
  obtain ⟨p,hp,g,hg,he,hgk⟩:=route
  have hpk:SignedPath E p k true:=.cons he hgk
  exact ⟨p,hp,g,hg,he,hC.reverse_path hp hk hpk,hpk,
    hgk.append (hC.reverse_path hJ hk (.singleton hJk))⟩
end IsComponent
namespace ForbiddenConfiguration
universe u
variable {S:Type u} {P:Specification S} {C:ProfileSet S}
lemma chan_paths (h:ForbiddenConfiguration P C):
    ∃ D:ProfileSet S,IsComponent (SecondaryEdge P C) D /\
    ∃ I J k s p n g j h',
      ProfileTriple P I J k /\ J ∈ D /\ k ∈ D /\ ({s}:Set S) ∈ D /\
      (AxProfile P s).Nonempty /\ PositivePath (PrimaryEdge P) (AxProfile P s) I /\
      ProfileTriple P p n g /\ p ∈ D /\ g ∈ D /\ n ∈ ObservationLayers P C /\
      SignedPath (SecondaryEdge P C) k p true /\
      SignedPath (SecondaryEdge P C) p k true /\
      SignedPath (SecondaryEdge P C) g J false /\
      DirectLayer P C j /\ SignedPath (SecondaryEdge P C) k j true /\
      DirectLayer P C h' /\ SignedPath (SecondaryEdge P C) k h' false /\
      SignedPath (SecondaryEdge P C) p h' true:=by
  obtain ⟨D,hD,hplain,hneg,I,J,k,s,hI,hJ,hk,hs,hax,hpath⟩:=h
  have path_layer {T A:Set S} {b:Bool}
      (hp:SignedPath (SecondaryEdge P C) T A b) (hA:A ∈ ObservationLayers P C):
      T ∈ ObservationLayers P C:=by
    cases hp with
    | nil => exact hA
    | cons he ht => cases he with
      | positive hsrc _ _ => exact hsrc
      | negative hsrc _ _ _ => exact hsrc
  have layer_of_plain {T:Set S} (ht:PlainLayer P C T):T ∈ ObservationLayers P C:=by
    obtain ⟨A,hA,hp⟩:=ht.1
    exact path_layer hp hA.1
  have hJ':=layer_of_plain (hplain J hJ)
  have hk':=layer_of_plain (hplain k hk)
  have hJk:SecondaryEdge P C J k false:=.positive hJ' hk' (.codomain hI)
  obtain ⟨p,hp,g,hg,he,hkp,hpk,hgJ⟩:=hD.negative_routes hJ hk hJk hneg
  cases he with
  | negative _ hn _ htr =>
      obtain ⟨⟨h',hh',hkh'⟩,⟨j,hj,hkj⟩⟩:=hplain k hk
      exact ⟨D,hD,I,J,k,s,p,_,g,j,h',hI,hJ,hk,hs,hax,hpath,
        htr,hp,hg,hn,hkp,hpk,hgJ,hj,hkj,hh',hkh',hpk.append hkh'⟩
end ForbiddenConfiguration
end S_wpc_barendregt_geuvers_klop
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
open Classical
structure Emb {S:Type u} (P:Specification S) (Γ:Ctx S)
    (γ:Modes) (Δ:Ctx S) (δ:Modes) where
  idx:Nat -> Nat
  valid:ValidContext P Δ
  typed:∀ n A,Lookup Γ n A -> Ty P Δ (.var (idx n)) (A.rename idx)
  modes:∀ n,δ (idx n) = γ n
namespace Emb
variable {S:Type u} {P:Specification S}
    {Γ Δ Θ:Ctx S} {γ δ θ:Modes}
def refl (hv:ValidContext P Γ) (γ:Modes):Emb P Γ γ Γ γ where
  idx:=id
  valid:=hv
  typed n A hn:=by simpa only [Tm.ren_id,id_eq] using Ty.lookup hv hn
  modes _:=rfl
lemma typing (e:Emb P Γ γ Δ δ) {M A:Tm S} (h:Ty P Γ M A):
    Ty P Δ (M.rename e.idx) (A.rename e.idx):=h.rename e.valid e.idx e.typed
lemma moded (e:Emb P Γ γ Δ δ) {M:Tm S} {m:Mode}
    (h:Moded γ M m):Moded δ (M.rename e.idx) m:=h.rename _ e.modes
def comp (e:Emb P Γ γ Δ δ) (f:Emb P Δ δ Θ θ):Emb P Γ γ Θ θ where
  idx:=f.idx ∘ e.idx
  valid:=f.valid
  typed n A hn:=by simpa only [Tm.ren_comp,Tm.rename,Function.comp_apply] using f.typing (e.typed n A hn)
  modes n:=(f.modes _).trans (e.modes n)
def cons {A:Tm S} {s:S} (hA:Ty P Γ A (.sort s)) (d:Mode):
    Emb P Γ γ (A :: Γ) (modeCons d γ) where
  idx:=Nat.succ
  valid:=.cons hA.valid hA
  typed _n _B hn:=.weaken (Ty.lookup hA.valid hn) hA
  modes _:=rfl
def lift (e:Emb P Γ γ Δ δ) {A:Tm S} {s:S}
    (hA:Ty P Γ A (.sort s)) (d:Mode):
    Emb P (A :: Γ) (modeCons d γ) (A.rename e.idx :: Δ) (modeCons d δ) where
  idx:=Tm.liftRen e.idx
  valid:=.cons e.valid (e.typing hA)
  typed n B hn:=by
    cases hn with
    | zero =>
      simpa only [Tm.ren_comp,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,Function.comp_def,Tm.rename] using Ty.var (e.typing hA)
    | succ D hn =>
      simpa only [Tm.ren_comp,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,Function.comp_def,Tm.rename] using Ty.weaken (e.typed _ _ hn) (e.typing hA)
  modes n:=by cases n with | zero => rfl | succ n => exact e.modes n
end Emb
namespace ProofContext
variable {S:Type u} {Γ:Ctx S} {γ:Modes}
lemma proof_cons (h:ProofContext Γ γ) {T F:Tm S} (hT:T.Target):
    ProofContext (Tm.arrow .pp T F :: Γ) (modeCons .proof γ):=by
  intro n A hn hm
  cases hn with
  | zero => exact ⟨_,_,rfl,hT.rename _⟩
  | succ C hn =>
    obtain ⟨R,F,rfl,hR⟩:=h _ _ hn hm
    exact ⟨_,_,rfl,hR.rename _⟩
end ProofContext
namespace Tm
variable {S:Type u}
lemma AllData.wellModed {M:Tm S} (h:M.AllData):
    Moded (fun _ => .data) M .data:=by
  have he:modeCons .data (fun _ => Mode.data) = fun _ => Mode.data:=by
    funext n; cases n <;> rfl
  induction h with
  | var n => exact .var n
  | sort s => exact .sort s
  | app hf ha ihf iha => exact .app ihf iha
  | lam hA hb ihA ihb => apply Moded.lam ihA; simpa only [Label.domain,Label.result,he] using ihb
  | pi hA hB ihA ihB => apply Moded.pi ihA; simpa only [Label.domain,he] using ihB
lemma Target.arrow {D T:Tm S} (hT:T.Target)
    (hD:S_wpc_barendregt_geuvers_klop.Normal D.erase):(Tm.arrow .dp D T).Target:=by
  refine ⟨.step _ (hT.1.rename _),?_⟩
  exact hD.pi (by simpa only [erase_ren] using hT.2.rename Nat.succ)
end Tm
structure Witnesses {S:Type u} (P:Specification S) (Γ:Ctx S)
    (γ:Modes) where
  type:Set S -> Tm S
  value:Set S -> Tm S
  allData:∀ I,FeasibleProfile P I -> (type I).AllData
  normal:∀ I,FeasibleProfile P I -> S_wpc_barendregt_geuvers_klop.Normal (type I).erase
  sorted:∀ I,FeasibleProfile P I -> SortAt P Γ (type I) I
  typed:∀ I,FeasibleProfile P I -> Ty P Γ (value I) (type I)
  type_mode:∀ I,FeasibleProfile P I -> Moded γ (type I) .data
  value_mode:∀ I,FeasibleProfile P I -> Moded γ (value I) .data
namespace Witnesses
variable {S:Type u} {P:Specification S} {Γ Δ:Ctx S} {γ δ:Modes}
def rename (W:Witnesses P Γ γ) (e:Emb P Γ γ Δ δ):Witnesses P Δ δ where
  type I:=(W.type I).rename e.idx
  value I:=(W.value I).rename e.idx
  allData I hI:=(W.allData I hI).rename _
  normal I hI:=by simpa only [Tm.erase_ren] using (W.normal I hI).rename e.idx
  sorted I hI s hs:=e.typing (W.sorted I hI s hs)
  typed I hI:=e.typing (W.typed I hI)
  type_mode I hI:=e.moded (W.type_mode I hI)
  value_mode I hI:=e.moded (W.value_mode I hI)
end Witnesses
def Transfer {S:Type u} (P:Specification S) (Γ:Ctx S) (γ:Modes)
    (A B:Tm S):Prop:=
  ∃ t,Ty P (A :: Γ) t (B.rename Nat.succ) /\ Moded (modeCons .proof γ) t .proof
namespace Transfer
variable {S:Type u} {P:Specification S} {Γ Δ:Ctx S} {γ δ:Modes}
    {A B C D:Tm S} {s t r:S}
lemma refl (hA:Ty P Γ A (.sort s)):Transfer P Γ γ A A:=
  ⟨_,.var hA,.var 0⟩
lemma sorted (h:Transfer P Γ γ A B):∃ s,Ty P Γ A (.sort s):=by
  obtain ⟨_,ht,_⟩:=h
  cases ht.valid with | cons _ hs => exact ⟨_,hs⟩
lemma rename (h:Transfer P Γ γ A B) (e:Emb P Γ γ Δ δ):
    Transfer P Δ δ (A.rename e.idx) (B.rename e.idx):=by
  obtain ⟨_,hA⟩:=h.sorted
  obtain ⟨M,ht,hm⟩:=h
  refine ⟨M.rename (Tm.liftRen e.idx),?_,(e.lift hA .proof).moded hm⟩
  simpa only [Emb.lift,Tm.ren_comp,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,Function.comp_def] using (e.lift hA .proof).typing ht
lemma trans (h:Transfer P Γ γ A B) (h':Transfer P Γ γ B C):Transfer P Γ γ A C:=by
  obtain ⟨_,hA⟩:=h.sorted
  obtain ⟨x,hx,mx⟩:=h
  obtain ⟨y,hy,my⟩:=h'.rename (Emb.cons hA .proof)
  refine ⟨y.instantiate x,?_,my.instantiate mx⟩
  simpa only [Tm.instRaise,Emb.cons] using hy.instantiate hx
lemma positive (hA:Ty P Γ A (.sort s)) (hD:Ty P Γ D (.sort t))
    (hr:P.rule t s r) (hDm:Moded γ D .data):
    Transfer P Γ γ A (Tm.arrow .dp D A):=by
  refine ⟨Tm.constLam .dp (D.rename Nat.succ) (.var 0),?_,?_⟩
  . have hpi:Ty P (A :: Γ) (Tm.arrow .dp (D.rename Nat.succ) (A.rename Nat.succ)) (.sort r):=by
      simpa only [Tm.arrow_ren,Tm.rename] using Ty.weaken (hD.arrow (l:=.dp) hA hr) hA
    simpa only [Tm.arrow_ren] using
      Ty.constLam (.var hA) (.weaken hD hA) hpi
  . exact (hDm.raise .proof).constLam (.var 0)
lemma converter (hC:Ty P Γ (Tm.arrow .pp A B) (.sort r))
    (hA:Ty P Γ A (.sort s)):
    Transfer P (Tm.arrow .pp A B :: Γ) (modeCons .proof γ)
      (A.rename Nat.succ) (B.rename Nat.succ):=by
  let hA':=Ty.weaken hA hC
  have hc:=Ty.weaken (Ty.var hC) hA'
  have hx:=Ty.var hA'
  refine ⟨.app .pp (.var 1) (.var 0),?_,.app (.var 1) (.var 0)⟩
  simp only [Tm.arrow_ren,Tm.rename] at hc
  exact Ty.apply_arrow hc hx
end Transfer
end
section
universe u
variable {S:Type u} {P:Specification S}
def Prov (P:Specification S) (Γ:Ctx S) (γ:Modes) (A:Tm S):Prop:=
  ∃ p,Ty P Γ p A /\ Moded γ p .proof
namespace Prov
variable {Γ Δ:Ctx S} {γ δ:Modes} {A B:Tm S} {s:S}
lemma rename (h:Prov P Γ γ A) (e:Emb P Γ γ Δ δ):
    Prov P Δ δ (A.rename e.idx):=by
  obtain ⟨p,hp,mp⟩:=h
  exact ⟨_,e.typing hp,e.moded mp⟩
lemma of_var (hA:Ty P Γ A (.sort s)):
    Prov P (A :: Γ) (modeCons .proof γ) (A.rename Nat.succ):=
  ⟨_,.var hA,.var 0⟩
lemma apply_arrow (h:Prov P Γ γ (Tm.arrow .pp A B)) (ha:Prov P Γ γ A):
    Prov P Γ γ B:=by
  obtain ⟨p,hp,mp⟩:=h
  obtain ⟨a,ha,ma⟩:=ha
  exact ⟨_,hp.apply_arrow ha,.app mp ma⟩
lemma constLam {D:Tm S} {t:S} (h:Prov P Γ γ A)
    (hD:Ty P Γ D (.sort s)) (mD:Moded γ D .data)
    (hpi:Ty P Γ (Tm.arrow .dp D A) (.sort t)):
    Prov P Γ γ (Tm.arrow .dp D A):=by
  obtain ⟨p,hp,mp⟩:=h
  exact ⟨_,hp.constLam hD hpi,mD.constLam mp⟩
lemma data_sections {T Q:Tm S} (hs:Ty P Γ T (.sort s)):
    Prov P (T :: Γ) (modeCons .data γ) Q ↔
    ∀ Δ δ (e:Emb P Γ γ Δ δ) (a:Tm S),Ty P Δ a (T.rename e.idx) ->
      Moded δ a .data -> Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a):=by
  constructor
  . intro h Δ δ e a ha ma
    obtain ⟨p,hp,mp⟩:=h.rename (e.lift hs .data)
    exact ⟨_,hp.instantiate ha,mp.instantiate ma⟩
  . intro h
    have hv:=h _ _ (Emb.cons hs .data) (.var 0) (.var hs) (.var 0)
    have he:Tm.single (.var 0:Tm S) ∘ Tm.liftRen Nat.succ = Tm.var:=by
      funext n; cases n <;> rfl
    simpa only [Emb.cons,Tm.instantiate,Tm.sub_ren,he,Tm.sub_var] using hv
end Prov
namespace Transfer
variable {Γ Δ:Ctx S} {γ δ:Modes} {A B D:Tm S} {s t:S}
lemma prove (h:Transfer P Γ γ A B) (hp:Prov P Γ γ A):Prov P Γ γ B:=by
  obtain ⟨t,ht,mt⟩:=h
  obtain ⟨p,hp,mp⟩:=hp
  exact ⟨_,by simpa only [Tm.instRaise] using ht.instantiate hp,mt.instantiate mp⟩
lemma abstract (h:Transfer P Γ γ A B) (mA:Moded γ A .data)
    (hpi:Ty P Γ (Tm.arrow .pp A B) (.sort s)):
    Prov P Γ γ (Tm.arrow .pp A B):=by
  obtain ⟨p,hp,mp⟩:=h
  exact ⟨_,.abstraction hp hpi,.lam mA mp⟩
lemma project {l:Label} {a:Tm S} (ha:Ty P Γ a A)
    (ma:Moded γ a l.domain) (hl:l.result = .proof)
    (hp:Ty P Γ (.pi l A B) (.sort s)):Transfer P Γ γ (.pi l A B) (B.instantiate a):=by
  have ht:=Ty.application (Ty.var hp) (Ty.weaken ha hp)
  have hm:Moded (modeCons .proof γ) (.app l (.var 0) (a.rename Nat.succ)) l.result:=
    .app (hl.symm ▸ Moded.var 0) (ma.raise .proof)
  exact ⟨_,by simpa only [Tm.rename,Tm.instRen] using ht,hl ▸ hm⟩
lemma apply_to {l:Label} {a:Tm S} (ha:Ty P Γ a A)
    (ma:Moded γ a l.domain) (hl:l.result = .proof)
    (hp:Ty P Γ (Tm.arrow l A B) (.sort s)):Transfer P Γ γ (Tm.arrow l A B) B:=by
  simpa only [Tm.arrow,Tm.instRaise] using project (B:=B.rename Nat.succ) ha ma hl hp
 lemma apply_to_proof (ha:Prov P Γ γ A)
    (hpi:Ty P Γ (Tm.arrow .pp A B) (.sort s)):
    Transfer P Γ γ (Tm.arrow .pp A B) B:=by
  obtain ⟨a,ha,ma⟩:=ha
  exact apply_to ha ma rfl hpi
end Transfer
end
universe u
open Classical
variable {S:Type u} {P:Specification S}
def Carries (Γ:Ctx S) (γ:Modes) (T:Tm S) (J:Set S):Prop:=
  ∃ Δ δ,∃ e:Emb P Γ γ Δ δ,ProofContext Δ δ /\ ∃ U:Tm S,
    U.Target /\ Moded δ U .data /\ SortAt P Δ U J /\
    Transfer P Δ δ (T.rename e.idx) U
namespace Witnesses
variable {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    {T:Tm S} {I J:Set S}
lemma reset {K:Set S} {s:S} (hA:Ty P Γ T (.sort s))
    (htr:ProfileTriple P I J K) (acc:Carries (P:=P) Γ γ T I):
    ∃ Δ δ,∃ e:Emb P Γ γ Δ δ,ProofContext Δ δ /\
      Transfer P Δ δ (T.rename e.idx) ((W.type J).rename e.idx):=by
  obtain ⟨Δ,δ,e,hΔ,U,hU,_,tU,tr⟩:=acc
  let W':=W.rename e
  obtain ⟨r,hr⟩:=htr.product.1
  obtain ⟨a,ha,b,hb,hab⟩:=htr.output ▸ hr
  have conv:=(tU a ha).arrow (l:=.pp) (W'.sorted J htr.codomain b hb) hab
  let f:=Emb.cons (γ:=δ) conv Mode.proof
  have out:=(tr.rename f).trans (Transfer.converter conv (tU a ha))
  refine ⟨_,_,e.comp f,hΔ.proof_cons hU,?_⟩
  simpa only [Emb.comp,W',Witnesses.rename,Tm.ren_comp,f,Emb.cons] using out
include W in
lemma liftCarry {K:Set S} {s:S} (hA:Ty P Γ T (.sort s))
    (htr:ProfileTriple P I J K) (acc:Carries (P:=P) Γ γ T J):Carries (P:=P) Γ γ T K:=by
  obtain ⟨Δ,δ,e,hΔ,U,hU,mU,tU,tr⟩:=acc
  let W':=W.rename e
  have dom:=W'.sorted I htr.domain
  have m:=W'.type_mode I htr.domain
  obtain ⟨r,hr⟩:=htr.product.1
  obtain ⟨a,ha,b,hb,hab⟩:=htr.output ▸ hr
  exact ⟨_,_,e,hΔ,_,hU.arrow (W'.normal I htr.domain),m.arrow mU,
    dom.arrow tU .dp (by rw [htr.output]),
    tr.trans (Transfer.positive (tU b hb) (dom a ha) hab m)⟩
include W in
lemma carry_path {b:Bool} (hp:SignedPath (PrimaryEdge P) I J b)
    (hI:FeasibleProfile P I) (hv:ValidContext P Γ) (hc:ProofContext Γ γ)
    (hT:T.Target) (hm:Moded γ T .data) (ht:SortAt P Γ T I):
    Carries (P:=P) Γ γ T J:=by
  obtain ⟨s,hs⟩:=hI.1
  apply hp.foldAlong (a:=false) (fun J _ => Carries (P:=P) Γ γ T J)
  . refine ⟨Γ,γ,Emb.refl hv γ,hc,T,hT,hm,ht,?_⟩
    simpa only [Emb.refl,Tm.ren_id] using Transfer.refl (γ:=γ) (ht s hs)
  . intro X Y p q _ he _ acc
    cases he with
    | inclusion _ _ sub =>
      obtain ⟨Δ,δ,e,hΔ,U,hU,mU,tU,tr⟩:=acc
      exact ⟨_,_,e,hΔ,U,hU,mU,tU.mono sub.1,tr⟩
    | codomain triple => exact W.liftCarry (ht s hs) triple acc
    | @domain X B K triple =>
      obtain ⟨Δ,δ,e,hΔ,tr⟩:=W.reset (ht s hs) triple acc
      let W':=W.rename e
      have hf:=triple.codomain
      exact W.liftCarry (ht s hs) triple ⟨_,_,e,hΔ,W'.type B,
        ⟨.terminal (W'.allData B hf),W'.normal B hf⟩,W'.type_mode B hf,W'.sorted B hf,tr⟩
lemma terminal_transfer {C:ProfileSet S} (hC:IsComponent (PrimaryEdge P) C)
    {I₁ J₁ K₁ I₂ J₂ K₂:Set S}
    (h₁:ProfileTriple P I₁ J₁ K₁) (hk₁:K₁ ∈ C)
    (h₂:ProfileTriple P I₂ J₂ K₂) (hi₂:I₂ ∈ C)
    (hv:ValidContext P Γ) (hc:ProofContext Γ γ):
    ∃ Δ δ,∃ e:Emb P Γ γ Δ δ,ProofContext Δ δ /\
      Transfer P Δ δ ((W.type J₁).rename e.idx) ((W.type J₂).rename e.idx):=by
  obtain ⟨b,hp⟩:=hC.connected hk₁ hi₂
  have route:=SignedPath.cons (PrimaryEdge.codomain h₁) hp
  obtain ⟨s,hs⟩:=h₁.codomain.1
  apply W.reset (W.sorted J₁ h₁.codomain s hs) h₂
  exact W.carry_path route h₁.codomain hv hc
    ⟨.terminal (W.allData J₁ h₁.codomain),W.normal J₁ h₁.codomain⟩
    (W.type_mode J₁ h₁.codomain) (W.sorted J₁ h₁.codomain)
end Witnesses
def TerminalProfile (P:Specification S) (C:ProfileSet S) (J:Set S):Prop:=
  ∃ I K,ProfileTriple P I J K /\ I ∈ C /\ K ∈ C
lemma TerminalProfile.feasible {C:ProfileSet S} {J:Set S}
    (h:TerminalProfile P C J):FeasibleProfile P J:=by
  obtain ⟨I,K,ht,_,_⟩:=h
  exact ht.codomain
abbrev TerminalNet {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ) (C:ProfileSet S):=
  ∀ J J',TerminalProfile P C J -> TerminalProfile P C J' -> Transfer P Γ γ (W.type J) (W.type J')
namespace Witnesses
variable {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    {C:ProfileSet S}
lemma sortedOne (I:Set S) (h:FeasibleProfile P I):Ty P Γ (W.type I) (.sort h.1.choose):=
  W.sorted I h _ h.1.choose_spec
lemma terminal_network [Fintype S] (hC:IsComponent (PrimaryEdge P) C)
    (hv:ValidContext P Γ) (hc:ProofContext Γ γ):
    ∃ Δ δ,∃ e:Emb P Γ γ Δ δ,ProofContext Δ δ /\ TerminalNet (W.rename e) C:=by
  let T:={J // TerminalProfile P C J}
  have build (F:Finset (T × T)):∃ Δ δ,∃ e:Emb P Γ γ Δ δ,ProofContext Δ δ /\
      ∀ q ∈ F,Transfer P Δ δ ((W.type q.1).rename e.idx) ((W.type q.2).rename e.idx):=by
    induction F using Finset.induction_on with
    | empty => exact ⟨_,_,Emb.refl hv γ,hc,by simp⟩
    | insert a F _ ih =>
      obtain ⟨Δ,δ,e,hΔ,hs⟩:=ih
      obtain ⟨_,_,u,_,hu⟩:=a.1.property
      obtain ⟨_,_,v,hv',_⟩:=a.2.property
      obtain ⟨_,_,f,hΘ,new⟩:=(W.rename e).terminal_transfer hC u hu v hv' e.valid hΔ
      refine ⟨_,_,e.comp f,hΘ,fun q hq => ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hq
      . simpa only [Emb.comp,Witnesses.rename,Tm.ren_comp] using new
      . simpa only [Emb.comp,Tm.ren_comp] using
          (hs q hq).rename f
  obtain ⟨_,_,e,hΔ,h⟩:=build Finset.univ
  exact ⟨_,_,e,hΔ,fun J K hJ hK => h (⟨J,hJ⟩,⟨K,hK⟩) (Finset.mem_univ _)⟩
end Witnesses
def ProofParity {Γ:Ctx S} {γ:Modes}
    (W:Witnesses P Γ γ) (C:ProfileSet S) (A B:Tm S) (b:Bool):Prop:=
  ∀ Δ δ (e:Emb P Γ γ Δ δ),
    let pos:=fun X:Tm S => Prov P Δ δ (X.rename e.idx)
    let neg:=fun X J => Transfer P Δ δ (Tm.rename e.idx X) ((W.type J).rename e.idx)
    let each:=fun f:Set S -> Prop => ∀ J,TerminalProfile P C J -> f J
    match b with
    | false => (pos A -> pos B) /\ each (fun J => neg A J -> neg B J)
    | true => each (fun J => neg A J -> pos B) /\ each (fun J => pos A -> neg B J)
namespace ProofParity
variable {Γ:Ctx S} {γ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {A B D:Tm S} {b:Bool} {s t r:S}
lemma refl:ProofParity W C A A false:=by
  intro Δ δ e
  exact ⟨id,fun _ _ => id⟩
lemma compose {k:Bool} (p:ProofParity W C A B b)
    (q:ProofParity W C B D k) (anchor:k = true -> ∃ J,TerminalProfile P C J):
    ProofParity W C A D (if k then !b else b):=by
  intro Δ δ e
  specialize p Δ δ e
  specialize q Δ δ e
  cases k <;> cases b
  . exact ⟨q.1 ∘ p.1,fun J h => q.2 J h ∘ p.2 J h⟩
  . exact ⟨fun J h => q.1 ∘ p.1 J h,fun J h => q.2 J h ∘ p.2 J h⟩
  . exact ⟨fun J h => q.1 J h ∘ p.2 J h,fun J h => q.2 J h ∘ p.1⟩
  . obtain ⟨J,h⟩:=anchor rfl
    exact ⟨q.1 J h ∘ p.2 J h,fun K g => q.2 K g ∘ p.1 K g⟩
lemma positive (h:ProofParity W C A B b)
    (hB:Ty P Γ B (.sort s)) (hD:Ty P Γ D (.sort t))
    (mD:Moded γ D .data) {d:Tm S}
    (hd:Ty P Γ d D) (md:Moded γ d .data)
    (hpi:Ty P Γ (Tm.arrow .dp D B) (.sort r)):
    ProofParity W C A (Tm.arrow .dp D B) b:=by
  apply compose (k:=false) h _ (by simp)
  intro Δ δ e
  have hD':=e.typing hD
  have hpi':Ty P Δ (Tm.arrow .dp (D.rename e.idx) (B.rename e.idx)) (.sort r):=by
    simpa only [Tm.arrow_ren,Tm.rename] using e.typing hpi
  have hp:=Transfer.apply_to (e.typing hd) (e.moded md) (l:=.dp) rfl hpi'
  simp only [Tm.arrow_ren]
  exact ⟨fun hb => hb.constLam hD' (e.moded mD) hpi',fun _ _ ht => hp.trans ht⟩
lemma negative (h:ProofParity W C A B b)
    (τ:TerminalNet W C)
    {J₀:Set S} (hJ₀:TerminalProfile P C J₀)
    (hB:Ty P Γ B (.sort s)) (mB:Moded γ B .data)
    (hpi:Ty P Γ (Tm.arrow .pp B (W.type J₀)) (.sort r)):
    ProofParity W C A (Tm.arrow .pp B (W.type J₀)) (!b):=by
  apply compose (k:=true) h _ (fun _ => ⟨J₀,hJ₀⟩)
  intro Δ δ e
  have hpi':Ty P Δ (Tm.arrow .pp (B.rename e.idx) ((W.type J₀).rename e.idx)) (.sort r):=by
    simpa only [Tm.arrow_ren,Tm.rename] using e.typing hpi
  have conv:TerminalNet (W.rename e) C:=fun J K hJ hK =>
    (τ J K hJ hK).rename e
  simp only [Tm.arrow_ren]
  constructor <;> intro J hJ hb
  . exact (hb.trans (conv J J₀ hJ hJ₀)).abstract
      (e.moded mB) hpi'
  . exact (Transfer.apply_to_proof hb hpi').trans (conv J₀ J hJ₀ hJ)
end ProofParity
def Continuation {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    (C:ProfileSet S) (Q:Tm S):Prop:=
  ∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ)
    J,TerminalProfile P C J ->
    Transfer P Δ δ (Q.rename e.idx) ((W.type J).rename e.idx) ->
    Prov P Δ δ ((W.type J).rename e.idx)
def StableEx {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    (C:ProfileSet S) (Q:Tm S):Prop:=
  ∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ),
    Continuation (W.rename e) C (Q.rename e.idx) -> Prov P Δ δ (Q.rename e.idx)
namespace Continuation
variable {Γ Δ:Ctx S} {γ δ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {Q:Tm S}
lemma rename (h:Continuation W C Q) (e:Emb P Γ γ Δ δ):
    Continuation (W.rename e) C (Q.rename e.idx):=by
  intro Θ θ f J hJ ht
  have hh:=h Θ θ (e.comp f) J hJ
  simp only [Witnesses.rename,Tm.ren_comp] at ht ⊢
  exact hh ht
lemma map {B:Tm S} (h:Continuation W C Q) (tr:Transfer P Γ γ Q B):Continuation W C B:=
  fun _ _ e J hJ hc => h _ _ e J hJ ((tr.rename e).trans hc)
end Continuation
namespace Transfer
variable {Γ:Ctx S} {γ:Modes} {A B:Tm S} {s t:S}
lemma project_pi {l:Label} (hA:Ty P Γ A (.sort s))
    (hpi:Ty P Γ (.pi l A B) (.sort t)) (hl:l.result = .proof):
    Transfer P (A :: Γ) (modeCons l.domain γ) ((Tm.pi l A B).rename Nat.succ) B:=by
  have h:=project (γ:=modeCons l.domain γ) (B:=B.rename (Tm.liftRen Nat.succ))
    (Ty.var hA) (.var 0) hl (Ty.weaken hpi hA)
  have eq:Tm.single (.var 0:Tm S) ∘ Tm.liftRen Nat.succ = Tm.var:=by
    funext n; cases n <;> rfl
  simpa only [Tm.instantiate,Tm.sub_ren,eq,Tm.sub_var,Tm.rename] using h
end Transfer
namespace StableEx
variable {Γ Δ:Ctx S} {γ δ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {Q A B:Tm S} {s t:S}
lemma rename (h:StableEx W C Q) (e:Emb P Γ γ Δ δ):
    StableEx (W.rename e) C (Q.rename e.idx):=by
  intro Θ θ f hk
  have hk':Continuation (W.rename (e.comp f)) C (Q.rename (e.comp f).idx):=by
    simpa only [Continuation,Emb.comp,Witnesses.rename,Tm.ren_comp] using hk
  simpa only [Emb.comp,Tm.ren_comp] using h Θ θ (e.comp f) hk'
lemma terminal {J:Set S} (hJ:TerminalProfile P C J):StableEx W C (W.type J):=by
  intro Δ δ e hk
  have hr:=hk Δ δ (Emb.refl e.valid δ) J hJ
  simp only [Witnesses.rename,Emb.refl,Tm.ren_id] at hr
  exact hr (.refl (e.typing (W.sortedOne _ hJ.feasible)))
lemma product {l:Label} (hA:Ty P Γ A (.sort s))
    (mA:Moded γ A .data) (hpi:Ty P Γ (.pi l A B) (.sort t))
    (hl:l.result = .proof)
    (hB:StableEx (W.rename (Emb.cons hA l.domain)) C B):
    StableEx W C (.pi l A B):=by
  intro Δ δ e hk
  let hA':=e.typing hA
  let d:Emb P Δ δ (A.rename e.idx :: Δ) (modeCons l.domain δ):=
    Emb.cons hA' l.domain
  have hpi':Ty P Δ (.pi l (A.rename e.idx) (B.rename (Tm.liftRen e.idx))) (.sort t):=
    e.typing hpi
  have hp:=Transfer.project_pi (γ:=δ) hA' hpi' hl
  have hb:Prov P (A.rename e.idx :: Δ) (modeCons l.domain δ) (B.rename (Tm.liftRen e.idx)):=by
    apply hB _ _ (e.lift hA l.domain)
    have cont:=(hk.rename d).map hp
    simpa only [Continuation,Emb.lift,Emb.cons,d,Witnesses.rename,
      Tm.ren_comp,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,Function.comp_def] using cont
  obtain ⟨b,hb,mb⟩:=hb
  have ml:Moded δ (.lam l (A.rename e.idx) b) l.result:=
    .lam (e.moded mA) (by simpa only [hl] using mb)
  exact ⟨_,.abstraction hb hpi',by simpa only [hl] using ml⟩
lemma arrow {l:Label} (hA:Ty P Γ A (.sort s))
    (mA:Moded γ A .data) (hpi:Ty P Γ (Tm.arrow l A B) (.sort t))
    (hl:l.result = .proof) (hB:StableEx W C B):
    StableEx W C (Tm.arrow l A B):=
  product hA mA hpi hl (hB.rename (Emb.cons hA l.domain))
end StableEx
namespace ProofParity
variable {Γ:Ctx S} {γ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {A B:Tm S} {s t:S}
lemma into (h:ProofParity W C A B false) (hA:Ty P Γ A (.sort s)):
    Transfer P Γ γ A B:=by
  have hp:=(h _ _ (Emb.cons hA .proof)).1 (Prov.of_var hA)
  exact hp
lemma down (h:ProofParity W C A B false) (hs:StableEx W C A)
    (hB:Ty P Γ B (.sort t)):Transfer P Γ γ B A:=by
  let d:Emb P Γ γ (B :: Γ) (modeCons .proof γ):=Emb.cons hB .proof
  apply hs _ _ d
  intro Δ δ e J hJ hc
  have back:=(h Δ δ (d.comp e)).2 J hJ
  have input:=(Prov.of_var (γ:=γ) hB).rename e
  simp only [d,Emb.comp,Emb.cons,Witnesses.rename,Tm.ren_comp] at back hc input ⊢
  exact (back hc).prove input
end ProofParity
inductive PWrap (S:Type u)
  | identity
  | positive:PWrap S -> Tm S -> PWrap S
  | negative:PWrap S -> Tm S -> PWrap S
namespace PWrap
def apply:PWrap S -> Tm S -> Tm S
  | .identity,T => T
  | .positive R D,T => Tm.arrow .dp D (R.apply T)
  | .negative R F,T => Tm.arrow .pp (R.apply T) F
def rename (ρ:Nat -> Nat):PWrap S -> PWrap S
  | .identity => .identity
  | .positive R D => .positive (R.rename ρ) (D.rename ρ)
  | .negative R F => .negative (R.rename ρ) (F.rename ρ)
def subst (σ:SubEnv S):PWrap S -> PWrap S
  | .identity => .identity
  | .positive R D => .positive (R.subst σ) (D.subst σ)
  | .negative R F => .negative (R.subst σ) (F.subst σ)
lemma apply_ren (R:PWrap S) (T:Tm S) (ρ:Nat -> Nat):
    (R.apply T).rename ρ = (R.rename ρ).apply (T.rename ρ):=by
  induction R <;> simp_all only [apply,rename,Tm.arrow_ren]
lemma apply_sub (R:PWrap S) (T:Tm S) (σ:SubEnv S):
    (R.apply T).subst σ = (R.subst σ).apply (T.subst σ):=by
  induction R <;> simp_all only [apply,subst,Tm.arrow_sub]
def containsNegative:PWrap S -> Bool
  | .identity => false
  | .positive R _ => R.containsNegative
  | .negative _ _ => true
lemma ren_id (R:PWrap S):R.rename id = R:=by
  induction R <;> simp_all only [rename,Tm.ren_id]
lemma ren_comp (R:PWrap S) (ρ σ:Nat -> Nat):
    (R.rename σ).rename ρ = R.rename (ρ ∘ σ):=by
  induction R <;> simp_all only [rename,Tm.ren_comp]
lemma instRaise (R:PWrap S) (a:Tm S):
    (R.rename Nat.succ).subst (Tm.single a) = R:=by
  induction R <;> simp_all only [rename,subst,Tm.sub_lift_single]
inductive Form {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    (C:ProfileSet S) (I:Set S):Set S -> Bool -> PWrap S -> Prop
  | identity:Form W C I I false .identity
  | inclusion {J K b R}:Form W C I J b R -> K ⊆ J -> Form W C I K b R
  | positive {A J K b R}:Form W C I J b R -> ProfileTriple P A J K ->
      Form W C I K b (.positive R (W.type A))
  | negative {J B K b R}:Form W C I J b R -> ProfileTriple P J B K -> J ∈ C -> K ∈ C ->
      Form W C I K (!b) (.negative R (W.type B))
namespace Form
variable {Γ:Ctx S} {γ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {I J K:Set S} {a b:Bool} {R:PWrap S}
lemma rename {Δ:Ctx S} {δ:Modes}
    (h:Form W C I J b R) (e:Emb P Γ γ Δ δ):
    Form (W.rename e) C I J b (R.rename e.idx):=by
  induction h with
  | identity => exact .identity
  | inclusion h hh ih => exact ih.inclusion hh
  | positive h ht ih => exact ih.positive ht
  | negative h ht hi hk ih => exact ih.negative ht hi hk
lemma edge (h:Form W C I J a R) (he:PrimaryEdge P J K b) (hJ:J ∈ C) (hK:K ∈ C):
    ∃ R',Form W C I K (Bool.xor a b) R':=by
  cases he with
  | inclusion hJ' hK' hsub => simpa only [Bool.xor_false] using Exists.intro R (h.inclusion hsub.1)
  | domain ht => simpa only [Bool.xor_true] using Exists.intro _ (h.negative ht hJ hK)
  | codomain ht => simpa only [Bool.xor_false] using Exists.intro _ (h.positive ht)
lemma path (h:Form W C I J a R)
    (hp:SignedPath (fun x y s => PrimaryEdge P x y s /\ x ∈ C /\ y ∈ C) J K b):
    ∃ R',Form W C I K (Bool.xor a b) R':=by
  exact hp.foldAlong (fun K p => ∃ R',Form W C I K p R') ⟨R,h⟩
    (fun _ he _ ⟨_,hr⟩ => hr.edge he.1 he.2.1 he.2.2)
lemma evaluate (h:Form W C I J b R)
    (τ:TerminalNet W C)
    {T:Tm S} (ht:SortAt P Γ T I) (mt:Moded γ T .data):
    (SortAt P Γ (R.apply T) J /\ Moded γ (R.apply T) .data /\
      ProofParity W C T (R.apply T) b) /\
    (StableEx W C T ∨ R.containsNegative = true -> StableEx W C (R.apply T)):=by
  induction h with
  | identity => exact ⟨⟨ht,mt,ProofParity.refl⟩,by simp [containsNegative,apply]⟩
  | inclusion h hsub ih => exact ⟨⟨ih.1.1.mono hsub,ih.1.2⟩,ih.2⟩
  | @positive A J K b R h htr ih =>
    obtain ⟨⟨hs,ms,par⟩,stable⟩:=ih
    have dom:=W.sortedOne A htr.domain
    have mode:=W.type_mode A htr.domain
    have sorts:=(W.sorted A htr.domain).arrow hs .dp (K:=K) (by rw [htr.output])
    have pi:=sorts _ htr.product.1.choose_spec
    exact ⟨⟨sorts,mode.arrow ms,par.positive (hs _ htr.codomain.1.choose_spec) dom mode
      (W.typed A htr.domain) (W.value_mode A htr.domain) pi⟩,
      fun h => StableEx.arrow dom mode pi rfl (stable h)⟩
  | @negative J B K b R h htr hJ hK ih =>
    obtain ⟨⟨hs,ms,par⟩,_⟩:=ih
    have dom:=hs _ htr.domain.1.choose_spec
    have sorts:=hs.arrow (W.sorted B htr.codomain) .pp (K:=K) (by rw [htr.output])
    have pi:=sorts _ htr.product.1.choose_spec
    have term:TerminalProfile P C B:=⟨J,K,htr,hJ,hK⟩
    exact ⟨⟨sorts,ms.arrow (W.type_mode B htr.codomain),par.negative τ term dom ms pi⟩,
      fun _ => StableEx.arrow dom ms pi rfl (.terminal term)⟩
lemma sound (h:Form W C I J b R)
    (τ:TerminalNet W C)
    {T:Tm S} (ht:SortAt P Γ T I) (mt:Moded γ T .data):
    SortAt P Γ (R.apply T) J /\ Moded γ (R.apply T) .data /\
      ProofParity W C T (R.apply T) b:=(evaluate h τ ht mt).1
lemma stable (h:Form W C I J b R)
    (τ:TerminalNet W C)
    {T:Tm S} (ht:SortAt P Γ T I) (mt:Moded γ T .data):
    (StableEx W C T -> StableEx W C (R.apply T)) /\
      (R.containsNegative = true -> StableEx W C (R.apply T)):=by
  have extract:=(evaluate h τ ht mt).2
  exact ⟨extract ∘ Or.inl,extract ∘ Or.inr⟩
end Form
end PWrap
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
open Classical
variable {S:Type u} {P:Specification S}
namespace PWrap.Form
variable {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    {C:ProfileSet S} {I J:Set S} {b:Bool}
lemma of_path (hC:IsComponent (PrimaryEdge P) C) (hI:I ∈ C) (hJ:J ∈ C)
    (hp:SignedPath (PrimaryEdge P) I J b):∃ R,Form W C I J b R:=by
  obtain ⟨R,hr⟩:=(Form.identity (W:=W) (C:=C) (I:=I)).path (hC.restrict_path hI hJ hp)
  exact ⟨R,by simpa only [Bool.false_xor] using hr⟩
end PWrap.Form
structure QRoute {Γ:Ctx S} {γ:Modes}
    (W:Witnesses P Γ γ) (C:ProfileSet S) (b I:Set S) where
  codomain:Set S
  product:Set S
  triple:ProfileTriple P I codomain product
  inCode:PWrap S
  inFormed:inCode.Form W C b codomain false
  outCode:PWrap S
  outFormed:outCode.Form W C product b false
namespace QRoute
variable {Γ Δ:Ctx S} {γ δ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {b I:Set S}
def rename (R:QRoute W C b I) (e:Emb P Γ γ Δ δ):
    QRoute (W.rename e) C b I where
  codomain:=R.codomain
  product:=R.product
  triple:=R.triple
  inCode:=R.inCode.rename e.idx
  inFormed:=R.inFormed.rename e
  outCode:=R.outCode.rename e.idx
  outFormed:=R.outFormed.rename e
end QRoute
structure Setup (P:Specification S) (Γ:Ctx S) (γ:Modes)
    (C:ProfileSet S) where
  wits:Witnesses P Γ γ
  converters:∀ J J',TerminalProfile P C J -> TerminalProfile P C J' ->
    Transfer P Γ γ (wits.type J) (wits.type J')
  base:Set S
  domain:Set S
  product:Set S
  triple:ProfileTriple P domain base product
  domain_mem:domain ∈ C
  base_mem:base ∈ C
  product_mem:product ∈ C
  inCode:PWrap S
  inFormed:inCode.Form wits C base domain false
  outCode:PWrap S
  outFormed:outCode.Form wits C product base false
  quantifiers:∀ I,DirectLayer P C I -> QRoute wits C base I
namespace Setup
section
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
def rename (L:Setup P Γ γ C) (e:Emb P Γ γ Δ δ):Setup P Δ δ C where
  wits:=L.wits.rename e
  converters J J' hJ hJ':=by
    exact (L.converters J J' hJ hJ').rename e
  base:=L.base
  domain:=L.domain
  product:=L.product
  triple:=L.triple
  domain_mem:=L.domain_mem
  base_mem:=L.base_mem
  product_mem:=L.product_mem
  inCode:=L.inCode.rename e.idx
  inFormed:=L.inFormed.rename e
  outCode:=L.outCode.rename e.idx
  outFormed:=L.outFormed.rename e
  quantifiers I hI:=(L.quantifiers I hI).rename e
def bottom (L:Setup P Γ γ C):Tm S:=L.wits.type L.base
lemma terminal_base (L:Setup P Γ γ C):TerminalProfile P C L.base:=
  ⟨L.domain,L.product,L.triple,L.domain_mem,L.product_mem⟩
def Fml (L:Setup P Γ γ C) (A:Tm S):Prop:=
  SortAt P Γ A L.base /\ Moded γ A .data /\ StableEx L.wits C A
lemma Fml.rename {L:Setup P Γ γ C} {A:Tm S} (h:L.Fml A)
    (e:Emb P Γ γ Δ δ):(L.rename e).Fml (A.rename e.idx):=
  ⟨fun _ hs => e.typing (h.1 _ hs),e.moded h.2.1,h.2.2.rename e⟩
lemma bottom_formula (L:Setup P Γ γ C):L.Fml L.bottom:=
  ⟨L.wits.sorted L.base L.triple.codomain,L.wits.type_mode L.base L.triple.codomain,
    StableEx.terminal L.terminal_base⟩
variable (L:Setup P Γ γ C) {A B:Tm S}
def imp (A B:Tm S):Tm S:=
  L.outCode.apply (Tm.arrow .pp (L.inCode.apply A) B)
lemma imp_ren (e:Emb P Γ γ Δ δ) (A B:Tm S):
    (L.imp A B).rename e.idx = (L.rename e).imp (A.rename e.idx) (B.rename e.idx):=by
  simp only [imp,PWrap.apply_ren,Tm.arrow_ren,rename]
lemma bottom_ren (e:Emb P Γ γ Δ δ):
    L.bottom.rename e.idx = (L.rename e).bottom:=rfl
lemma Fml.sorted {A:Tm S} (h:L.Fml A):
    ∃ s,Ty P Γ A (.sort s):=by
  obtain ⟨s,hs⟩:=L.triple.codomain.1
  exact ⟨s,h.1 s hs⟩
lemma formulaShell {X:Tm S} {I:Set S} {R:PWrap S}
    (w:R.Form L.wits C I L.base false) (hI:I.Nonempty)
    (t:SortAt P Γ X I) (m:Moded γ X .data) (k:StableEx L.wits C X):
    L.Fml (R.apply X) /\ (Prov P Γ γ (R.apply X) ↔ Prov P Γ γ X):=by
  obtain ⟨s,hs⟩:=hI
  obtain ⟨a,ma,p⟩:=w.sound L.converters t m
  exact ⟨⟨a,ma,(w.stable L.converters t m).1 k⟩,
    (p.down k (a _ L.triple.codomain.1.choose_spec)).prove,(p.into (t s hs)).prove⟩
lemma impRule (hA:L.Fml A) (hB:L.Fml B):
    L.Fml (L.imp A B) /\ (Transfer P Γ γ A B ↔ Prov P Γ γ (L.imp A B)):=by
  obtain ⟨ha,ma,pa⟩:=L.inFormed.sound L.converters hA.1 hA.2.1
  have hs:=ha.arrow hB.1 .pp (by rw [L.triple.output]:L.product ⊆ _)
  obtain ⟨r,hr⟩:=L.triple.product.1
  obtain ⟨s,hss,t,htt,hst⟩:=L.triple.output ▸ hr
  have hx:=StableEx.arrow (ha s hss) ma (hs r hr) (l:=.pp) rfl hB.2.2
  have hm:=ma.arrow (l:=.pp) hB.2.1
  obtain ⟨form,read⟩:=L.formulaShell L.outFormed L.triple.product.1 hs hm hx
  refine ⟨form,fun f => ?_,fun f => ?_⟩
  . exact read.mpr (((pa.down hA.2.2 (ha s hss)).trans f).abstract ma (hs r hr))
  . have d:=ha s hss
    have g:=(read.mp f).rename (Emb.cons d .proof)
    rw [Tm.arrow_ren] at g
    exact (pa.into (hA.1 t htt)).trans (g.apply_arrow (Prov.of_var d))
lemma imp_formula (hA:L.Fml A) (hB:L.Fml B):L.Fml (L.imp A B):=(L.impRule hA hB).1
lemma imp_intro (hA:L.Fml A) (hB:L.Fml B)
    (ht:Transfer P Γ γ A B):Prov P Γ γ (L.imp A B):=(L.impRule hA hB).2.1 ht
lemma imp_elim (hA:L.Fml A) (hB:L.Fml B)
    (hf:Prov P Γ γ (L.imp A B)) (hp:Prov P Γ γ A):Prov P Γ γ B:=((L.impRule hA hB).2.2 hf).prove hp
lemma imp_intro_future (hA:L.Fml A) (hB:L.Fml B)
    (h:∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ),
      Prov P Δ δ (A.rename e.idx) -> Prov P Δ δ (B.rename e.idx)):
    Prov P Γ γ (L.imp A B):=by
  obtain ⟨s,hs⟩:=hA.sorted L
  exact L.imp_intro hA hB (h _ _ (Emb.cons hs .proof) (Prov.of_var hs))
lemma recover (hA:L.Fml A)
    (k:∀ Δ δ (e:Emb P Γ γ Δ δ),Transfer P Δ δ (A.rename e.idx) (L.rename e).bottom ->
      Prov P Δ δ (L.rename e).bottom):Prov P Γ γ A:=by
  obtain ⟨s,hs⟩:=hA.sorted L
  have extract:=hA.2.2 _ _ (Emb.refl hs.valid γ)
  simp only [Emb.refl,Tm.ren_id] at extract
  apply extract
  intro Δ δ e J hJ test
  simp only [Witnesses.rename,Emb.refl,Tm.ren_id] at test ⊢
  let K:=L.rename e
  have toBase:=K.converters J K.base hJ K.terminal_base
  have toJ:=K.converters K.base J K.terminal_base hJ
  exact toJ.prove (k Δ δ e (test.trans toBase))
lemma dne (hA:L.Fml A)
    (hw:Prov P Γ γ (L.imp (L.imp A L.bottom) L.bottom)):Prov P Γ γ A:=by
  apply L.recover hA
  intro Δ δ e test
  have hab:=(hA.rename e)
  have hb:=(L.rename e).bottom_formula
  apply (L.rename e).imp_elim ((L.rename e).imp_formula hab hb) hb _ ((L.rename e).imp_intro hab hb test)
  simpa only [L.imp_ren,L.bottom_ren] using hw.rename e
end
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I:Set S} {T Q:Tm S} {s:S}
def all (R:QRoute L.wits C L.base I) (T Q:Tm S):Tm S:=
  R.outCode.apply (.pi .dp T ((R.inCode.rename Nat.succ).apply Q))
 lemma binderRule (R:QRoute L.wits C L.base I)
    (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hs:Ty P Γ T (.sort s))
    (hQ:(L.rename (Emb.cons hs .data)).Fml Q):
    L.Fml (all R T Q) /\ (Prov P Γ γ (all R T Q) ↔
      ∀ Δ δ (e:Emb P Γ γ Δ δ) (a:Tm S),Ty P Δ a (T.rename e.idx) ->
        Moded δ a .data -> Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a)):=by
  let e:=Emb.cons (γ:=γ) hs Mode.data
  let F:=R.inFormed.rename e
  obtain ⟨hq,mq,pq⟩:=F.sound (L.rename e).converters hQ.1 hQ.2.1
  let raw:=Tm.pi .dp T ((R.inCode.rename Nat.succ).apply Q)
  have ht:SortAt P Γ raw R.product:=by
    intro r hr
    obtain ⟨a,ha,b,hb,hab⟩:=R.triple.output ▸ hr
    exact .product (hT a ha) (hq b hb) hab
  have mt:Moded γ raw .data:=.pi mT mq
  obtain ⟨r,hr⟩:=R.triple.product.1
  have st:=StableEx.product hs mT (ht r hr) rfl
    ((F.stable (L.rename e).converters hQ.1 hQ.2.1).1 hQ.2.2)
  obtain ⟨form,read⟩:=L.formulaShell R.outFormed R.triple.product.1 ht mt st
  refine ⟨form,read.trans (Iff.trans ?_ (Prov.data_sections hs))⟩
  obtain ⟨b,hb⟩:=L.triple.codomain.1
  obtain ⟨c,hc⟩:=R.triple.codomain.1
  constructor
  . intro h
    have f:=h.rename e
    exact (pq.down hQ.2.2 (hq c hc)).prove ((Transfer.project_pi hs (ht r hr) rfl).prove f)
  . intro h
    obtain ⟨p,hp,mp⟩:=(pq.into (hQ.1 b hb)).prove h
    exact ⟨_,.abstraction hp (ht r hr),.lam mT mp⟩
end Setup
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace Transfer
variable {Γ:Ctx S} {γ:Modes} {A B:Tm S} {s t:S}
lemma of_conversion (hA:Ty P Γ A (.sort s)) (hB:Ty P Γ B (.sort t))
    (hc:Converts A B):Transfer P Γ γ A B:=
  ⟨_,.conversion (.var hA) (.weaken hB hA) (hc.rename Nat.succ),.var 0⟩
end Transfer
def EquivF (P:Specification S) (Γ:Ctx S) (γ:Modes) (A B:Tm S):Prop:=
  Transfer P Γ γ A B /\ Transfer P Γ γ B A
namespace EquivF
variable {Γ Δ:Ctx S} {γ δ:Modes} {A B D:Tm S} {s t r:S}
lemma refl (hA:Ty P Γ A (.sort s)):EquivF P Γ γ A A:=
  ⟨.refl hA,.refl hA⟩
lemma symm (h:EquivF P Γ γ A B):EquivF P Γ γ B A:=⟨h.2,h.1⟩
lemma trans (h:EquivF P Γ γ A B) (k:EquivF P Γ γ B D):
    EquivF P Γ γ A D:=⟨h.1.trans k.1,k.2.trans h.2⟩
lemma of_conversion (hA:Ty P Γ A (.sort s)) (hB:Ty P Γ B (.sort t))
    (hc:Converts A B):EquivF P Γ γ A B:=
  ⟨.of_conversion hA hB hc,.of_conversion hB hA (.symm _ _ hc)⟩
lemma preconvert (h:EquivF P Γ γ B D) (hA:Ty P Γ A (.sort s))
    (conv:Converts A B):EquivF P Γ γ A D:=by
  obtain ⟨_,hB⟩:=h.1.sorted
  exact (of_conversion hA hB conv).trans h
end EquivF
namespace PWrap
variable {T T':Tm S}
lemma apply_converts (R:PWrap S) (h:Converts T T'):Converts (R.apply T) (R.apply T'):=by
  induction R with
  | identity => exact h
  | positive R D ih => exact .pi (.refl _) (ih.rename Nat.succ)
  | negative R F ih => exact .pi ih (.refl _)
namespace Form
variable {Γ:Ctx S} {γ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {I J K:Set S} {a:Bool} {R:PWrap S}
 lemma exists_even_negative (hC:IsComponent (PrimaryEdge P) C)
    {r:Set S} (hr:r ∈ C) (ho:SignedPath (PrimaryEdge P) r r true) (hI:I ∈ C) (hJ:J ∈ C):
    ∃ R,Form W C I J false R /\ R.containsNegative = true:=by
  obtain ⟨R,hR⟩:=Form.of_path W hC hI hJ (hC.all_parities hr ho hI hJ true)
  let mark (K:Set S) (b:Bool):=∃ Q,Form W C I K b Q /\ (b = false -> Q.containsNegative = true)
  have path:=hC.restrict_path hJ hJ (hC.all_parities hr ho hJ hJ true)
  obtain ⟨Q,hQ,neg⟩:=path.foldAlong mark (show mark J true from ⟨R,hR,by simp⟩) (by
    rintro x y p b _ ⟨edge,src,dst⟩ _ ⟨Q,h,n⟩
    cases edge with
    | inclusion _ _ sub => rw [Bool.xor_false]; exact ⟨Q,h.inclusion sub.1,n⟩
    | codomain ht => rw [Bool.xor_false]; exact ⟨_,h.positive ht,n⟩
    | domain ht => rw [Bool.xor_true]; exact ⟨_,h.negative ht src dst,fun _ => rfl⟩)
  exact ⟨Q,hQ,neg rfl⟩
end Form
end PWrap
inductive PosWrap (S:Type u)
  | identity
  | step:PosWrap S -> Tm S -> Tm S -> PosWrap S
namespace PosWrap
def apply:PosWrap S -> Tm S -> Tm S
  | .identity,T => T
  | .step R D _,T => Tm.arrow .dd D (R.apply T)
def inject:PosWrap S -> Tm S -> Tm S
  | .identity,t => t
  | .step R D _,t => Tm.constLam .dd D (R.inject t)
def project:PosWrap S -> Tm S -> Tm S
  | .identity,w => w
  | .step R _ e,w => R.project (.app .dd w e)
def rename (ρ:Nat -> Nat):PosWrap S -> PosWrap S
  | .identity => .identity
  | .step R D e => .step (R.rename ρ) (D.rename ρ) (e.rename ρ)
def subst (σ:SubEnv S):PosWrap S -> PosWrap S
  | .identity => .identity
  | .step R D e => .step (R.subst σ) (D.subst σ) (e.subst σ)
lemma apply_ren (R:PosWrap S) (T:Tm S) (ρ:Nat -> Nat):
    (R.apply T).rename ρ = (R.rename ρ).apply (T.rename ρ):=by
  induction R <;> simp_all only [apply,rename,Tm.arrow_ren]
lemma project_ren (R:PosWrap S) (w:Tm S) (ρ:Nat -> Nat):
    (R.project w).rename ρ = (R.rename ρ).project (w.rename ρ):=by
  induction R generalizing w <;> simp_all only [project,rename,Tm.rename]
lemma apply_sub (R:PosWrap S) (T:Tm S) (σ:SubEnv S):
    (R.apply T).subst σ = (R.subst σ).apply (T.subst σ):=by
  induction R <;> simp_all only [apply,subst,Tm.arrow_sub]
lemma inject_sub (R:PosWrap S) (t:Tm S) (σ:SubEnv S):
    (R.inject t).subst σ = (R.subst σ).inject (t.subst σ):=by
  induction R <;> simp_all only [inject,subst,Tm.constLam_sub]
lemma project_sub (R:PosWrap S) (w:Tm S) (σ:SubEnv S):
    (R.project w).subst σ = (R.subst σ).project (w.subst σ):=by
  induction R generalizing w <;> simp_all only [project,subst,Tm.subst]
lemma ren_comp (R:PosWrap S) (ρ τ:Nat -> Nat):
    (R.rename τ).rename ρ = R.rename (ρ ∘ τ):=by
  induction R <;> simp_all only [rename,Tm.ren_comp]
lemma ren_id (R:PosWrap S):R.rename id = R:=by
  induction R <;> simp_all only [rename,Tm.ren_id]
lemma instRaise (R:PosWrap S) (a:Tm S):
    (R.rename Nat.succ).subst (Tm.single a) = R:=by
  induction R <;> simp_all only [rename,subst,Tm.sub_lift_single]
lemma project_reduces (R:PosWrap S) {w w':Tm S}
    (h:Reduces w w'):Reduces (R.project w) (R.project w'):=by
  induction R generalizing w w' with
  | identity => exact h
  | step R D e ih => exact ih (h.app .refl)
lemma cancel (R:PosWrap S) (t:Tm S):Reduces (R.project (R.inject t)) t:=by
  induction R with
  | identity => exact .refl
  | step R D e ih =>
    exact (R.project_reduces (.single (positive_cancel .dd D e (R.inject t)))).trans ih
inductive Form {Γ:Ctx S} {γ:Modes} (W:Witnesses P Γ γ)
    (I:Set S):Set S -> PosWrap S -> Prop
  | identity:Form W I I .identity
  | inclusion {J K R}:Form W I J R -> K ⊆ J -> Form W I K R
  | positive {A J K R}:Form W I J R -> ProfileTriple P A J K ->
      Form W I K (.step R (W.type A) (W.value A))
namespace Form
variable {Γ:Ctx S} {γ:Modes} {W:Witnesses P Γ γ}
    {I J K:Set S} {R:PosWrap S}
lemma rename {Δ:Ctx S} {δ:Modes}
    (h:Form W I J R) (e:Emb P Γ γ Δ δ):Form (W.rename e) I J (R.rename e.idx):=by
  induction h with
  | identity => exact .identity
  | inclusion h hh ih => exact ih.inclusion hh
  | positive h ht ih => exact ih.positive ht
lemma path (h:Form W I J R) (hp:PositivePath (PrimaryEdge P) J K):
    ∃ R',Form W I K R':=by
  induction hp with
  | refl => exact ⟨R,h⟩
  | tail hp he ih =>
    obtain ⟨R',hr⟩:=ih
    cases he with
    | inclusion hJ hK hsub => exact ⟨_,hr.inclusion hsub.1⟩
    | codomain ht => exact ⟨_,hr.positive ht⟩
lemma sorted (h:Form W I J R) {T:Tm S} (ht:SortAt P Γ T I):
    SortAt P Γ (R.apply T) J:=by
  induction h with
  | identity => exact ht
  | inclusion h hh ih => exact ih.mono hh
  | positive h ht ih => exact (W.sorted _ ht.domain).arrow ih .dd (by rw [ht.output])
lemma modes (h:Form W I J R):
    (∀ T,Moded γ T .data -> Moded γ (R.apply T) .data) /\
    (∀ t,Moded γ t .data -> Moded γ (R.inject t) .data) /\
    (∀ w,Moded γ w .data -> Moded γ (R.project w) .data):=by
  induction h with
  | identity => exact ⟨fun _ h => h,fun _ h => h,fun _ h => h⟩
  | inclusion h hh ih => exact ih
  | @positive A J K R h ht ih =>
    exact ⟨fun T hT => (W.type_mode A ht.domain).arrow (ih.1 T hT),
      fun t ht' => (W.type_mode A ht.domain).constLam (ih.2.1 t ht'),
      fun w hw => ih.2.2 _ (.app hw (W.value_mode A ht.domain))⟩
lemma typed (h:Form W I J R) {T:Tm S} (ht:SortAt P Γ T I):
    (∀ t,Ty P Γ t T -> Ty P Γ (R.inject t) (R.apply T)) /\
    (∀ w,Ty P Γ w (R.apply T) -> Ty P Γ (R.project w) T):=by
  induction h with
  | identity => exact ⟨fun _ h => h,fun _ h => h⟩
  | inclusion h hh ih => exact ih
  | @positive A J K R h htr ih =>
    have hR:=h.sorted ht
    have hpi:SortAt P Γ (Tm.arrow .dd (W.type A) (R.apply T)) K:=
      (W.sorted A htr.domain).arrow hR .dd (by rw [htr.output])
    obtain ⟨r,hr⟩:=htr.product.1
    obtain ⟨s,hs,t,htt,hst⟩:=htr.output ▸ hr
    exact ⟨fun a ha => (ih.1 a ha).constLam (W.sorted A htr.domain s hs) (hpi r hr),
      fun w hw => ih.2 _ (hw.apply_arrow (W.typed A htr.domain))⟩
end Form
end PosWrap
structure DataTail (S:Type u) where
  sort:S
  positive:PosWrap S
  encode:PWrap S
  decode:PWrap S
namespace DataTail
def car (U:DataTail S):Tm S:=U.positive.apply (.sort U.sort)
def send (U:DataTail S) (Q:Tm S):Tm S:=U.positive.inject (U.encode.apply Q)
def read (U:DataTail S) (w:Tm S):Tm S:=U.decode.apply (U.positive.project w)
def rename (U:DataTail S) (ρ:Nat -> Nat):DataTail S:=
  ⟨U.sort,U.positive.rename ρ,U.encode.rename ρ,U.decode.rename ρ⟩
def subst (U:DataTail S) (σ:SubEnv S):DataTail S:=
  ⟨U.sort,U.positive.subst σ,U.encode.subst σ,U.decode.subst σ⟩
lemma car_ren (U:DataTail S) (ρ:Nat -> Nat):
    U.car.rename ρ = (U.rename ρ).car:=U.positive.apply_ren _ _
lemma read_ren (U:DataTail S) (w:Tm S) (ρ:Nat -> Nat):
    (U.read w).rename ρ = (U.rename ρ).read (w.rename ρ):=by
  simp only [read,rename,PosWrap.project_ren,PWrap.apply_ren]
lemma car_sub (U:DataTail S) (σ:SubEnv S):
    U.car.subst σ = (U.subst σ).car:=U.positive.apply_sub _ _
lemma send_sub (U:DataTail S) (Q:Tm S) (σ:SubEnv S):
    (U.send Q).subst σ = (U.subst σ).send (Q.subst σ):=by
  simp only [send,subst,PosWrap.inject_sub,PWrap.apply_sub]
lemma read_sub (U:DataTail S) (w:Tm S) (σ:SubEnv S):
    (U.read w).subst σ = (U.subst σ).read (w.subst σ):=by
  simp only [read,subst,PosWrap.project_sub,PWrap.apply_sub]
lemma ren_comp (U:DataTail S) (ρ τ:Nat -> Nat):
    (U.rename τ).rename ρ = U.rename (ρ ∘ τ):=by
  cases U; simp only [rename,PosWrap.ren_comp,PWrap.ren_comp]
lemma ren_id (U:DataTail S):U.rename id = U:=by
  cases U; simp only [rename,PosWrap.ren_id,PWrap.ren_id]
lemma instRaise (U:DataTail S) (a:Tm S):
    (U.rename Nat.succ).subst (Tm.single a) = U:=by
  cases U; simp only [rename,subst,PosWrap.instRaise,PWrap.instRaise]
structure Form {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) (J:Set S) (U:DataTail S):Prop where
  mem:{U.sort} ∈ C
  nonempty:(AxProfile P U.sort).Nonempty
  positive:U.positive.Form L.wits (AxProfile P U.sort) J
  encode:U.encode.Form L.wits C L.base {U.sort} false
  decode:U.decode.Form L.wits C {U.sort} L.base false
  negative:U.decode.containsNegative = true
namespace Form
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {J:Set S} {U:DataTail S}
lemma rename (h:Form L J U) (e:Emb P Γ γ Δ δ):
    Form (L.rename e) J (U.rename e.idx):=by
  refine ⟨h.mem,h.nonempty,h.positive.rename e,h.encode.rename e,h.decode.rename e,?_⟩
  have hn (R:PWrap S):(R.rename e.idx).containsNegative = R.containsNegative:=by
    induction R <;> simp_all only [PWrap.rename,PWrap.containsNegative]
  exact (hn U.decode).trans h.negative
lemma sort_sorted (_h:Form L J U):SortAt P Γ (.sort U.sort) (AxProfile P U.sort):=by
  obtain ⟨s,hs⟩:=L.triple.codomain.1
  intro t ht
  exact Ty.sort_of_valid (L.bottom_formula.1 s hs).valid ht
lemma carSort (h:Form L J U):SortAt P Γ U.car J:=h.positive.sorted h.sort_sorted
lemma carMode (h:Form L J U):Moded γ U.car .data:=
  h.positive.modes.1 _ (.sort _)
lemma send_typed (h:Form L J U) {Q:Tm S} (hQ:L.Fml Q):
    Ty P Γ (U.send Q) U.car /\ Moded γ (U.send Q) .data:=by
  obtain ⟨hE,mE,_⟩:=h.encode.sound L.converters hQ.1 hQ.2.1
  exact ⟨h.positive.typed h.sort_sorted |>.1 _ (hE U.sort rfl),h.positive.modes.2.1 _ mE⟩
lemma read_formula (h:Form L J U) {w:Tm S}
    (hw:Ty P Γ w U.car) (mw:Moded γ w .data):L.Fml (U.read w):=by
  have ht:=h.positive.typed h.sort_sorted |>.2 _ hw
  have mt:=h.positive.modes.2.2 _ mw
  have hs:SortAt P Γ (U.positive.project w) {U.sort}:=by intro s hs; cases hs; exact ht
  obtain ⟨hd,md,_⟩:=h.decode.sound L.converters hs mt
  exact ⟨hd,md,(h.decode.stable L.converters hs mt).2 h.negative⟩
lemma read_send (h:Form L J U) {Q:Tm S} (hQ:L.Fml Q):
    EquivF P Γ γ (U.read (U.send Q)) Q:=by
  obtain ⟨s,hs⟩:=L.triple.codomain.1
  obtain ⟨hE,mE,pE⟩:=h.encode.sound L.converters hQ.1 hQ.2.1
  have stE:=(h.encode.stable L.converters hQ.1 hQ.2.1).1 hQ.2.2
  obtain ⟨hD,mD,pD⟩:=h.decode.sound L.converters hE mE
  have he:EquivF P Γ γ (U.encode.apply Q) Q:=
    ⟨pE.down hQ.2.2 (hE U.sort rfl),pE.into (hQ.1 s hs)⟩
  have hd:EquivF P Γ γ (U.decode.apply (U.encode.apply Q)) (U.encode.apply Q):=
    ⟨pD.down stE (hD s hs),pD.into (hE U.sort rfl)⟩
  have hm:=h.send_typed hQ
  have hf:=h.read_formula hm.1 hm.2
  have hc:Converts (U.read (U.send Q)) (U.decode.apply (U.encode.apply Q)):=
    U.decode.apply_converts (U.positive.cancel (U.encode.apply Q)).converts
  exact (hd.trans he).preconvert (hf.1 s hs) hc
lemma exists_tail (hC:IsComponent (PrimaryEdge P) C)
    {r:Set S} (hr:r ∈ C) (ho:SignedPath (PrimaryEdge P) r r true)
    (hJ:J ∈ ObservationLayers P C):∃ U,Form L J U:=by
  obtain ⟨u,hu,hne,hpath⟩:=hJ
  obtain ⟨R,hR⟩:=(PosWrap.Form.identity (W:=L.wits) (I:=AxProfile P u)).path hpath
  obtain ⟨E,hE⟩:=PWrap.Form.of_path L.wits hC L.base_mem hu
    (hC.all_parities hr ho L.base_mem hu false)
  obtain ⟨D,hD,hn⟩:=PWrap.Form.exists_even_negative (W:=L.wits) hC hr ho hu L.base_mem
  exact ⟨⟨u,R,E,D⟩,⟨hu,hne,hR,hE,hD,hn⟩⟩
end Form
end DataTail
end
section
universe u
variable {S:Type u}
inductive DWrap (S:Type u):Bool -> Type u
  | identity:DWrap S false
  | positive {b}:DWrap S b -> Tm S -> Tm S -> DWrap S b
  | negative {b}:DWrap S b -> DataTail S -> DWrap S (!b)
namespace DWrap
def apply {b}:DWrap S b -> Tm S -> Tm S
  | .identity,T => T
  | .positive R D _,T => Tm.arrow .dd D (R.apply T)
  | .negative R U,T => Tm.arrow .dd (R.apply T) U.car
def rename {b} (ρ:Nat -> Nat):DWrap S b -> DWrap S b
  | .identity => .identity
  | .positive R D e => .positive (R.rename ρ) (D.rename ρ) (e.rename ρ)
  | .negative R U => .negative (R.rename ρ) (U.rename ρ)
def subst {b} (σ:SubEnv S):DWrap S b -> DWrap S b
  | .identity => .identity
  | .positive R D e => .positive (R.subst σ) (D.subst σ) (e.subst σ)
  | .negative R U => .negative (R.subst σ) (U.subst σ)
def depth {b}:DWrap S b -> Nat
  | .identity => 0
  | .positive R _ _ => R.depth + 1
  | .negative R _ => R.depth + 1
lemma depth_ren {b} (R:DWrap S b) (ρ:Nat -> Nat):
    (R.rename ρ).depth = R.depth:=by
  induction R <;> simp_all only [rename,depth]
def argRen (b:Bool) (ρ:Nat -> Nat):Nat -> Nat:=if b then Tm.liftRen ρ else ρ
def argSub (b:Bool) (σ:SubEnv S):SubEnv S:=if b then Tm.liftSub σ else σ
mutual
  def build {b}:DWrap S b -> Tm S -> Tm S -> Tm S
    | .identity,_,a => a
    | .positive R D _,T,a => Tm.constLam .dd D (R.build T a)
    | @negative _ b R U,T,a =>
        .lam .dd (R.apply T) ((U.rename Nat.succ).send
          ((R.rename Nat.succ).observe (T.rename Nat.succ) (.var 0)
            (a.rename (argRen (!b) Nat.succ))))
  termination_by R _ _ => R.depth
  decreasing_by all_goals simp [depth_ren,depth]
  def observe {b}:DWrap S b -> Tm S -> Tm S -> Tm S -> Tm S
    | .identity,_,w,a => a.instantiate w
    | .positive R _ e,T,w,a => R.observe T (.app .dd w e) a
    | .negative R U,T,w,a => U.read (.app .dd w (R.build T a))
  termination_by R _ _ _ => R.depth
  decreasing_by all_goals simp [depth]
end
lemma apply_ren {b} (R:DWrap S b) (T:Tm S) (ρ:Nat -> Nat):
    (R.apply T).rename ρ = (R.rename ρ).apply (T.rename ρ):=by
  induction R <;> simp_all only [apply,rename,Tm.arrow_ren,DataTail.car_ren]
lemma apply_sub {b} (R:DWrap S b) (T:Tm S) (σ:SubEnv S):
    (R.apply T).subst σ = (R.subst σ).apply (T.subst σ):=by
  induction R <;> simp_all only [apply,subst,Tm.arrow_sub,DataTail.car_sub]
lemma ren_comp {b} (R:DWrap S b) (ρ τ:Nat -> Nat):
    (R.rename τ).rename ρ = R.rename (ρ ∘ τ):=by
  induction R <;> simp_all only [rename,Tm.ren_comp,DataTail.ren_comp]
lemma ren_id {b} (R:DWrap S b):R.rename id = R:=by
  induction R <;> simp_all only [rename,Tm.ren_id,DataTail.ren_id]
lemma instRaise {b} (R:DWrap S b) (a:Tm S):
    (R.rename Nat.succ).subst (Tm.single a) = R:=by
  induction R <;> simp_all only [rename,subst,Tm.sub_lift_single,DataTail.instRaise]
end DWrap
end
universe u
variable {S:Type u} {P:Specification S}
namespace Witnesses
variable {Γ Δ Θ:Ctx S} {γ δ θ:Modes}
lemma ren_comp (W:Witnesses P Γ γ) (e:Emb P Γ γ Δ δ)
    (f:Emb P Δ δ Θ θ):(W.rename e).rename f = W.rename (e.comp f):=by
  cases W
  simp only [rename,Emb.comp,Tm.ren_comp]
lemma ren_refl (W:Witnesses P Γ γ) (hv:ValidContext P Γ):
    W.rename (Emb.refl hv γ) = W:=by
  cases W
  simp only [rename,Emb.refl,Tm.ren_id]
end Witnesses
namespace Setup
variable {Γ Δ Θ:Ctx S} {γ δ θ:Modes} {C:ProfileSet S}
lemma Fml.ren_comp_iff (L:Setup P Γ γ C) (e:Emb P Γ γ Δ δ)
    (f:Emb P Δ δ Θ θ) (Q:Tm S):
    ((L.rename e).rename f).Fml Q ↔ (L.rename (e.comp f)).Fml Q:=by
  change (SortAt P Θ Q L.base /\ Moded θ Q .data /\ StableEx ((L.wits.rename e).rename f) C Q) ↔
    (SortAt P Θ Q L.base /\ Moded θ Q .data /\ StableEx (L.wits.rename (e.comp f)) C Q)
  rw [Witnesses.ren_comp]
lemma Fml.ren_refl_iff (L:Setup P Γ γ C) (hv:ValidContext P Γ) (Q:Tm S):
    (L.rename (Emb.refl hv γ)).Fml Q ↔ L.Fml Q:=by
  change (SortAt P Γ Q L.base /\ Moded γ Q .data /\ StableEx (L.wits.rename (Emb.refl hv γ)) C Q) ↔
    (SortAt P Γ Q L.base /\ Moded γ Q .data /\ StableEx L.wits C Q)
  rw [Witnesses.ren_refl]
def Family (L:Setup P Γ γ C) (T Q:Tm S):Prop:=
  ∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ)
    (a:Tm S),Ty P Δ a (T.rename e.idx) -> Moded δ a .data ->
    (L.rename e).Fml ((Q.rename (Tm.liftRen e.idx)).instantiate a)
namespace Family
variable {L:Setup P Γ γ C} {T Q:Tm S}
lemma rename (h:L.Family T Q) (e:Emb P Γ γ Δ δ):
    (L.rename e).Family (T.rename e.idx) (Q.rename (Tm.liftRen e.idx)):=by
  intro Θ θ f a ha ma
  have hh:=h Θ θ (e.comp f) a (by simpa only [Emb.comp,Tm.ren_comp] using ha) ma
  apply (Fml.ren_comp_iff L e f _).2
  convert hh using 1
  simp only [Tm.ren_comp,Emb.comp]
  have he:Tm.liftRen f.idx ∘ Tm.liftRen e.idx = Tm.liftRen (f.idx ∘ e.idx):=by
    funext n; cases n <;> rfl
  rw [he]
lemma instantiate (h:L.Family T Q) {a:Tm S}
    (ha:Ty P Γ a T) (ma:Moded γ a .data):L.Fml (Q.instantiate a):=by
  have hh:=h Γ γ (Emb.refl ha.valid γ) a (by simpa only [Emb.refl,Tm.ren_id] using ha) ma
  have he:Tm.liftRen id = id:=by funext n; cases n <;> rfl
  apply (Fml.ren_refl_iff L ha.valid _).1
  simpa only [Emb.refl,he,Tm.ren_id] using hh
lemma opened (h:L.Family T Q) {s:S} (ht:Ty P Γ T (.sort s)):
    (L.rename (Emb.cons ht .data)).Fml Q:=by
  have hh:=h _ _ (Emb.cons ht .data) (.var 0) (Ty.var ht) (.var 0)
  have heq:(Q.rename (Tm.liftRen Nat.succ)).instantiate (.var 0) = Q:=by
    simp only [Tm.instantiate,Tm.sub_ren]
    have he:Tm.single (.var 0:Tm S) ∘ Tm.liftRen Nat.succ = Tm.var:=by
      funext n; cases n <;> rfl
    rw [he,Tm.sub_var]
  exact heq ▸ hh
end Family
def DataArg (L:Setup P Γ γ C) (b:Bool) (T a:Tm S):Prop:=
  if b then L.Family T a else Ty P Γ a T /\ Moded γ a .data
namespace DataArg
variable {L:Setup P Γ γ C} {b:Bool} {T a:Tm S}
lemma rename (h:L.DataArg b T a) (e:Emb P Γ γ Δ δ):
    (L.rename e).DataArg b (T.rename e.idx) (a.rename (DWrap.argRen b e.idx)):=by
  cases b
  . exact ⟨e.typing h.1,e.moded h.2⟩
  . exact h.rename e
end DataArg
end Setup
namespace DWrap
inductive Form {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) (I:Set S):(J:Set S) -> {b:Bool} -> DWrap S b -> Prop
  | identity:Form L I I .identity
  | inclusion {J K b} {R:DWrap S b}:Form L I J R -> K ⊆ J -> Form L I K R
  | positive {A J K b} {R:DWrap S b}:Form L I J R -> ProfileTriple P A J K ->
      Form L I K (.positive R (L.wits.type A) (L.wits.value A))
  | negative {J B K b} {R:DWrap S b} {U:DataTail S}:
      Form L I J R -> ProfileTriple P J B K -> U.Form L B -> Form L I K (.negative R U)
namespace Form
section
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J K:Set S} {b:Bool} {R:DWrap S b}
lemma rename (h:Form L I J R) (e:Emb P Γ γ Δ δ):
    Form (L.rename e) I J (R.rename e.idx):=by
  induction h with
  | identity => exact .identity
  | inclusion h hh ih => exact ih.inclusion hh
  | positive h ht ih => exact ih.positive ht
  | negative h ht hU ih => exact ih.negative ht (hU.rename e)
lemma sorted (h:Form L I J R) {T:Tm S} (ht:SortAt P Γ T I):
    SortAt P Γ (R.apply T) J:=by
  induction h with
  | identity => exact ht
  | inclusion h hh ih => exact ih.mono hh
  | positive h ht ih => exact (L.wits.sorted _ ht.domain).arrow ih .dd (by rw [ht.output])
  | negative h ht hU ih => exact ih.arrow hU.carSort .dd (by rw [ht.output])
lemma mode (h:Form L I J R) {T:Tm S} (mt:Moded γ T .data):
    Moded γ (R.apply T) .data:=by
  induction h with
  | identity => exact mt
  | inclusion h hh ih => exact ih
  | positive h ht ih => exact (L.wits.type_mode _ ht.domain).arrow ih
  | negative h ht hU ih => exact ih.arrow hU.carMode
lemma edge (h:Form L I J R) (hC:IsComponent (PrimaryEdge P) C)
    {r:Set S} (hr:r ∈ C) (ho:SignedPath (PrimaryEdge P) r r true)
    {c:Bool} (he:SecondaryEdge P C J K c):∃ R',Form L I K (b:=Bool.xor b c) R':=by
  cases he with
  | positive hJ hK he =>
    cases he with
    | inclusion _ _ hsub => cases b <;> exact ⟨R,h.inclusion hsub.1⟩
    | codomain ht => cases b <;> exact ⟨_,h.positive ht⟩
  | negative hJ hB hK ht =>
    obtain ⟨U,hU⟩:=DataTail.Form.exists_tail (L:=L) hC hr ho hB
    cases b <;> exact ⟨_,h.negative ht hU⟩
lemma path (h:Form L I J R) (hC:IsComponent (PrimaryEdge P) C)
    {r:Set S} (hr:r ∈ C) (ho:SignedPath (PrimaryEdge P) r r true)
    {c:Bool} (hp:SignedPath (SecondaryEdge P C) J K c):∃ R',Form L I K (b:=Bool.xor b c) R':=by
  induction hp generalizing b R with
  | nil _ => cases b <;> exact ⟨R,h⟩
  | @cons J K M a c he hp ih =>
    obtain ⟨R',hR'⟩:=h.edge hC hr ho he
    obtain ⟨R'',hR''⟩:=ih hR'
    rw [← Bool.xor_assoc]; exact ⟨R'',hR''⟩
end
end Form
def reindex {b c:Bool} (h:b = c) (R:DWrap S b):DWrap S c:=h ▸ R
@[simp] lemma apply_reindex {b c:Bool} (h:b = c) (R:DWrap S b) (T:Tm S):
    (reindex h R).apply T = R.apply T:=by cases h; rfl
def append {b:Bool} (R:DWrap S b):{c:Bool} -> DWrap S c -> DWrap S (b.xor c)
  | _,.identity => reindex (by cases b <;> rfl) R
  | _,.positive Q D e => .positive (R.append Q) D e
  | _,@negative _ c Q U => reindex (by cases b <;> cases c <;> rfl) (.negative (R.append Q) U)
lemma apply_append {b c:Bool} (R:DWrap S b) (Q:DWrap S c) (T:Tm S):
    (R.append Q).apply T = Q.apply (R.apply T):=by
  induction Q with
  | identity => simp only [append,apply_reindex,apply]
  | positive Q D e ih => simp only [append,apply,ih]
  | @negative c Q U ih => simp only [append,apply_reindex,apply,ih]
namespace Form
lemma reindex {b c:Bool} (hb:b = c)
    {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J:Set S} {R:DWrap S b}
    (h:R.Form L I J):(DWrap.reindex hb R).Form L I J:=by cases hb; exact h
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J K:Set S} {b c:Bool}
    {R:DWrap S b} {Q:DWrap S c}
lemma append (h:R.Form L I J) (g:Q.Form L J K):(R.append Q).Form L I K:=by
  induction g with
  | identity => exact h.reindex _
  | inclusion g hs ih => exact ih.inclusion hs
  | positive g ht ih => exact ih.positive ht
  | @negative J B K c Q U g ht hU ih => exact (ih.negative ht hU).reindex _
end Form
end DWrap
abbrev Setup.Route {S:Type u} {P:Specification S} {Γ γ C} (L:Setup P Γ γ C):=QRoute L.wits C L.base
end S_wpc_barendregt_geuvers_klop.Labelled
namespace FiniteClassical
universe u
inductive Fml (α:Type u) where
  | atom:α -> Fml α
  | bot:Fml α
  | imp:Fml α -> Fml α -> Fml α
  deriving DecidableEq
namespace Fml
variable {α:Type u}
def neg (A:Fml α):=imp A bot
def eval (v:α -> Bool):Fml α -> Bool
  | atom a => v a
  | bot => false
  | imp A B => !(A.eval v) || B.eval v
end Fml
open Fml
variable {α:Type u}
inductive Derives:Set (Fml α) -> Fml α -> Prop
  | ax {Γ A}:A ∈ Γ -> Derives Γ A
  | intro {Γ A B}:Derives (insert A Γ) B -> Derives Γ (.imp A B)
  | elim {Γ A B}:Derives Γ (.imp A B) -> Derives Γ A -> Derives Γ B
  | dne {Γ A}:Derives Γ A.neg.neg -> Derives Γ A
namespace Derives
variable {Γ Δ:Set (Fml α)} {A B R:Fml α}
lemma mono (h:Derives Γ A) (hsub:Γ ⊆ Δ):Derives Δ A:=by
  induction h generalizing Δ with
  | ax h => exact .ax (hsub h)
  | intro h ih => exact .intro (ih (Set.insert_subset_insert hsub))
  | elim h k ih ik => exact .elim (ih hsub) (ik hsub)
  | dne h ih => exact .dne (ih hsub)
lemma weaken (h:Derives Γ A) (B:Fml α):Derives (insert B Γ) A:=
  h.mono (Set.subset_insert _ _)
lemma absurd (h:Derives Γ .bot):Derives Γ A:=
  .dne (.intro (h.weaken A.neg))
lemma atHead:Derives (insert A Γ) A:=.ax (Set.mem_insert _ _)
lemma impOfDecided (h:Derives Γ A ∨ Derives Γ A.neg):
    Derives Γ (A.imp B) ↔ (Derives Γ A -> Derives Γ B):=by
  refine ⟨Derives.elim,fun f => .intro ?_⟩
  rcases h with a | n
  . exact (f a).weaken _
  . exact .absurd (.elim (n.weaken _) atHead)
open Classical in
lemma stabilize (F:Fml α) (c:¬ Derives Γ .bot):
    ∃ Δ ⊇ Γ,¬ Derives Δ .bot /\ ∀ Θ ⊇ Δ,¬ Derives Θ .bot ->
      (F.eval (fun i => decide (Derives Θ (.atom i))) = true ↔ Derives Θ F):=by
  classical
  induction F generalizing Γ with
  | atom i => exact ⟨Γ,(fun _ h => h),c,fun _ _ _ => by simp [eval]⟩
  | bot => exact ⟨Γ,(fun _ h => h),c,fun _ _ hn => by simp [eval,hn]⟩
  | imp A B ia ib =>
    have step:∃ Δ ⊇ Γ,¬ Derives Δ .bot /\ (Derives Δ A ∨ Derives Δ A.neg):=by
      by_cases h:Derives (insert A Γ) .bot
      . exact ⟨Γ,(fun _ h => h),c,Or.inr (.intro h)⟩
      . exact ⟨_,Set.subset_insert _ _,h,Or.inl atHead⟩
    obtain ⟨X,hx,cx,dec⟩:=step
    obtain ⟨Y,hy,cy,ha⟩:=ia cx
    obtain ⟨Z,hz,cz,hb⟩:=ib cy
    refine ⟨Z,hx.trans (hy.trans hz),cz,?_⟩
    intro Θ hΘ cΘ
    have sub:=hy.trans (hz.trans hΘ)
    rw [impOfDecided (dec.imp (fun d => d.mono sub) (fun d => d.mono sub)),
      ← ha Θ (hz.trans hΘ) cΘ,← hb Θ hΘ cΘ]
    simp [eval,← Bool.not_eq_true]
    tauto
lemma tautology [DecidableEq α] (A:Fml α) (h:∀ v,A.eval v = true):Derives Γ A:=by
  classical
  apply Derives.dne
  apply Derives.intro
  by_contra c
  obtain ⟨Δ,sub,con,eq⟩:=stabilize A c
  exact con (.elim (.ax (sub (Set.mem_insert _ _))) ((eq Δ (fun _ h => h) con).mp (h _)))
end Derives
end FiniteClassical
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u v
open Classical
variable {S:Type u} {P:Specification S}
namespace Setup
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) {α:Type v}
 def interpret (a:α -> Tm S):FiniteClassical.Fml α -> Tm S
  | .atom i => a i
  | .bot => L.bottom
  | .imp A B => L.imp (interpret a A) (interpret a B)
 lemma interpret_ren (a:α -> Tm S) (F:FiniteClassical.Fml α)
    (e:Emb P Γ γ Δ δ):
    (L.interpret a F).rename e.idx = (L.rename e).interpret (fun i => (a i).rename e.idx) F:=by
  induction F with
  | atom i => rfl
  | bot => rfl
  | imp A B ihA ihB => simp only [interpret,L.imp_ren,ihA,ihB]
 lemma interpret_formula (a:α -> Tm S) (ha:∀ i,L.Fml (a i))
    (F:FiniteClassical.Fml α):L.Fml (L.interpret a F):=by
  induction F with
  | atom i => exact ha i
  | bot => exact L.bottom_formula
  | imp A B ihA ihB => exact L.imp_formula ihA ihB
 lemma propositional_sound {Ξ:Set (FiniteClassical.Fml α)} {F:FiniteClassical.Fml α}
    (h:FiniteClassical.Derives Ξ F) (a:α -> Tm S) (ha:∀ i,L.Fml (a i))
    (hp:∀ Q ∈ Ξ,Prov P Γ γ (L.interpret a Q)):Prov P Γ γ (L.interpret a F):=by
  induction h generalizing Γ γ L a with
  | ax h => exact hp _ h
  | @intro Ξ A B h ih =>
    apply L.imp_intro_future (L.interpret_formula a ha A) (L.interpret_formula a ha B)
    intro Δ δ e hA
    rw [L.interpret_ren]
    apply ih (L:=L.rename e) (fun i => (a i).rename e.idx) (fun i => (ha i).rename e)
    intro Q hQ
    rcases hQ with rfl | hQ
    . simpa only [L.interpret_ren] using hA
    . simpa only [L.interpret_ren] using (hp _ hQ).rename e
  | @elim Ξ A B h k ih ik =>
    exact L.imp_elim (L.interpret_formula a ha A) (L.interpret_formula a ha B) (ih L a ha hp) (ik L a ha hp)
  | @dne Ξ A h ih => exact L.dne (L.interpret_formula a ha A) (ih L a ha hp)
 lemma propositional_tautology {α:Type} (a:α -> Tm S) (ha:∀ i,L.Fml (a i))
    (F:FiniteClassical.Fml α) (hf:∀ v,F.eval v = true):
    Prov P Γ γ (L.interpret a F):=by
  classical
  apply L.propositional_sound (Ξ:=∅) _ a ha (by simp)
  exact FiniteClassical.Derives.tautology F hf
end Setup
end S_wpc_barendregt_geuvers_klop.Labelled
namespace FiniteClassical.Fml
universe u
variable {α:Type u}
def top:Fml α:=.imp .bot .bot
def conj (A B:Fml α):Fml α:=(A.imp B.neg).neg
def disj (A B:Fml α):Fml α:=(A.neg.conj B.neg).neg
def iff (A B:Fml α):Fml α:=(A.imp B).conj (B.imp A)
def chain (hs:List (Fml α)) (Q:Fml α):Fml α:=hs.foldr .imp Q
end FiniteClassical.Fml
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u v
variable {S:Type u} {P:Specification S}
namespace Setup
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C)
def top:Tm S:=L.imp L.bottom L.bottom
def neg (A:Tm S):Tm S:=L.imp A L.bottom
def conj (A B:Tm S):Tm S:=L.neg (L.imp A (L.neg B))
def disj (A B:Tm S):Tm S:=L.neg (L.conj (L.neg A) (L.neg B))
def iff (A B:Tm S):Tm S:=L.conj (L.imp A B) (L.imp B A)
lemma top_formula:L.Fml L.top:=L.imp_formula L.bottom_formula L.bottom_formula
lemma neg_formula {A:Tm S} (ha:L.Fml A):L.Fml (L.neg A):=L.imp_formula ha L.bottom_formula
lemma conj_formula {A B:Tm S} (ha:L.Fml A) (hb:L.Fml B):
    L.Fml (L.conj A B):=L.neg_formula (L.imp_formula ha (L.neg_formula hb))
lemma disj_formula {A B:Tm S} (ha:L.Fml A) (hb:L.Fml B):
    L.Fml (L.disj A B):=L.neg_formula (L.conj_formula (L.neg_formula ha) (L.neg_formula hb))
lemma iff_formula {A B:Tm S} (ha:L.Fml A) (hb:L.Fml B):
    L.Fml (L.iff A B):=L.conj_formula (L.imp_formula ha hb) (L.imp_formula hb ha)
lemma propositional_consequence {α:Type} (a:α -> Tm S) (ha:∀ i,L.Fml (a i))
    (hs:List (FiniteClassical.Fml α)) (Q:FiniteClassical.Fml α)
    (hv:∀ v,(FiniteClassical.Fml.chain hs Q).eval v = true)
    (hp:∀ R ∈ hs,Prov P Γ γ (L.interpret a R)):
    Prov P Γ γ (L.interpret a Q):=by
  have hf:=L.propositional_tautology a ha (FiniteClassical.Fml.chain hs Q) hv
  clear hv
  induction hs with
  | nil => exact hf
  | cons A hs ih =>
    apply ih (fun R hR => hp R (List.mem_cons_of_mem _ hR))
    exact L.imp_elim (L.interpret_formula a ha A) (L.interpret_formula a ha (FiniteClassical.Fml.chain hs Q))
      hf (hp A (List.mem_cons_self))
lemma top_intro:Prov P Γ γ L.top:=by
  obtain ⟨s,hs⟩:=L.bottom_formula.sorted L
  exact L.imp_intro L.bottom_formula L.bottom_formula (.refl hs)
lemma binaryRule {A B:Tm S} (hA:L.Fml A) (hB:L.Fml B)
    (hs:List (FiniteClassical.Fml Bool)) (Q:FiniteClassical.Fml Bool)
    (h:∀ v,(FiniteClassical.Fml.chain hs Q).eval v = true) (hp:∀ R ∈ hs,Prov P Γ γ (L.interpret (fun b:Bool => if b then B else A) R)):
    Prov P Γ γ (L.interpret (fun b:Bool => if b then B else A) Q):=
  L.propositional_consequence (fun b:Bool => if b then B else A)
    (fun b => by cases b; exact hA; exact hB) hs Q h hp
lemma conj_intro {A B:Tm S} (hA:L.Fml A) (hB:L.Fml B)
    (ha:Prov P Γ γ A) (hb:Prov P Γ γ B):Prov P Γ γ (L.conj A B):=
  L.binaryRule hA hB [.atom false,.atom true] ((.atom false:FiniteClassical.Fml Bool).conj (.atom true)) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro _ (rfl|rfl); exact ha; exact hb)
lemma conj_left {A B:Tm S} (hA:L.Fml A) (hB:L.Fml B)
    (hp:Prov P Γ γ (L.conj A B)):Prov P Γ γ A:=
  L.binaryRule hA hB [((.atom false:FiniteClassical.Fml Bool).conj (.atom true))] (.atom false) (by decide) (by simp only [List.mem_singleton]; rintro _ rfl; exact hp)
lemma conj_right {A B:Tm S} (hA:L.Fml A) (hB:L.Fml B)
    (hp:Prov P Γ γ (L.conj A B)):Prov P Γ γ B:=
  L.binaryRule hA hB [((.atom false:FiniteClassical.Fml Bool).conj (.atom true))] (.atom true) (by decide) (by simp only [List.mem_singleton]; rintro _ rfl; exact hp)
lemma iff_of_equivalent {A B:Tm S} (hA:L.Fml A) (hB:L.Fml B)
    (he:EquivF P Γ γ A B):Prov P Γ γ (L.iff A B):=
  L.conj_intro (L.imp_formula hA hB) (L.imp_formula hB hA)
    (L.imp_intro hA hB he.1) (L.imp_intro hB hA he.2)
lemma equivalent_of_iff {A B:Tm S} (hA:L.Fml A) (hB:L.Fml B)
    (hp:Prov P Γ γ (L.iff A B)):EquivF P Γ γ A B:=by
  have hab:=L.conj_left (L.imp_formula hA hB) (L.imp_formula hB hA) hp
  have hba:=L.conj_right (L.imp_formula hA hB) (L.imp_formula hB hA) hp
  exact ⟨(L.impRule hA hB).2.2 hab,(L.impRule hB hA).2.2 hba⟩
end Setup
end
section
universe u
variable {S:Type u}
namespace Converts
lemma app {l:Label} {f f' a a':Tm S} (hf:Converts f f') (ha:Converts a a'):
    Converts (.app l f a) (.app l f' a'):=by
  obtain ⟨g,hg,hg'⟩:=hf.join
  obtain ⟨u,hu,hu'⟩:=ha.join
  exact .trans _ _ _ (hg.app hu).converts (.symm _ _ (hg'.app hu').converts)
end Converts
namespace PWrap
lemma sub_ren (R:PWrap S) (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.rename ρ).subst σ = R.subst (σ ∘ ρ):=by
  induction R <;> simp_all only [rename,subst,Tm.sub_ren]
lemma ren_sub (R:PWrap S) (ρ:Nat -> Nat) (σ:SubEnv S):
    (R.subst σ).rename ρ = R.subst (fun n => (σ n).rename ρ):=by
  induction R <;> simp_all only [rename,subst,Tm.ren_sub]
end PWrap
namespace PosWrap
lemma sub_ren (R:PosWrap S) (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.rename ρ).subst σ = R.subst (σ ∘ ρ):=by
  induction R <;> simp_all only [rename,subst,Tm.sub_ren]
lemma ren_sub (R:PosWrap S) (ρ:Nat -> Nat) (σ:SubEnv S):
    (R.subst σ).rename ρ = R.subst (fun n => (σ n).rename ρ):=by
  induction R <;> simp_all only [rename,subst,Tm.ren_sub]
lemma project_converts (R:PosWrap S) {w w':Tm S} (h:Converts w w'):
    Converts (R.project w) (R.project w'):=by
  induction R generalizing w w' with
  | identity => exact h
  | step R D e ih => exact ih (.app h (.refl _))
end PosWrap
namespace DataTail
lemma sub_ren (U:DataTail S) (σ:SubEnv S) (ρ:Nat -> Nat):
    (U.rename ρ).subst σ = U.subst (σ ∘ ρ):=by
  cases U
  simp only [rename,subst,PWrap.sub_ren,PosWrap.sub_ren]
lemma ren_sub (U:DataTail S) (ρ:Nat -> Nat) (σ:SubEnv S):
    (U.subst σ).rename ρ = U.subst (fun n => (σ n).rename ρ):=by
  cases U
  simp only [rename,subst,PWrap.ren_sub,PosWrap.ren_sub]
lemma read_converts (U:DataTail S) {w w':Tm S} (h:Converts w w'):
    Converts (U.read w) (U.read w'):=U.decode.apply_converts (U.positive.project_converts h)
end DataTail
namespace DWrap
lemma sub_ren {b} (R:DWrap S b) (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.rename ρ).subst σ = R.subst (σ ∘ ρ):=by
  induction R <;> simp_all only [rename,subst,Tm.sub_ren,DataTail.sub_ren]
lemma ren_sub {b} (R:DWrap S b) (ρ:Nat -> Nat) (σ:SubEnv S):
    (R.subst σ).rename ρ = R.subst (fun n => (σ n).rename ρ):=by
  induction R <;> simp_all only [rename,subst,Tm.ren_sub,DataTail.ren_sub]
lemma argSub_shift (b:Bool) (σ:SubEnv S):
    argSub b (Tm.liftSub σ) ∘ argRen b Nat.succ =
      fun n => (argSub b σ n).rename (argRen b Nat.succ):=by
  cases b
  . rfl
  . funext n
    cases n with
    | zero => rfl
    | succ n => simp only [argSub,argRen,ite_true,Function.comp_apply,Tm.liftRen,
        S_wpc_barendregt_geuvers_klop.Expr.liftRen,Tm.liftSub,Tm.ren_comp]; rfl
def Children (M:{b:Bool} -> DWrap S b -> Prop) {b}:DWrap S b -> Prop
  | .identity => True
  | .positive R _ _ => M R
  | .negative R _ => M R /\ M (R.rename Nat.succ)
lemma pathFold {M:{b:Bool} -> DWrap S b -> Prop}
    (step:∀ {b} (R:DWrap S b),Children M R -> M R) {b} (R:DWrap S b):M R:=by
  generalize bound:R.depth = n
  induction n using Nat.strong_induction_on generalizing b R with
  | h n rec =>
    apply step
    cases R with
    | identity => trivial
    | positive R _ _ => exact rec _ (by simp [← bound,depth]) R rfl
    | @negative b R _ =>
      have ih:=rec R.depth (by simp [← bound,depth]) (b:=b)
      exact ⟨ih R rfl,ih _ (R.depth_ren _)⟩
lemma sub_build_observe {b} (R:DWrap S b):
    (∀ T a σ,(R.build T a).subst σ = (R.subst σ).build (T.subst σ) (a.subst (argSub b σ))) /\
    (∀ T w a σ,(R.observe T w a).subst σ =
      (R.subst σ).observe (T.subst σ) (w.subst σ) (a.subst (argSub (!b) σ))):=by
  induction R using pathFold with
  | step R child =>
   cases R with
   | identity =>
     constructor
     . intro T a σ; simp only [build,subst,argSub,Bool.false_eq_true,ite_false]
     . intro T w a σ
       simpa only [observe,subst,argSub,Bool.not_false,ite_true] using (Tm.instSub a w σ).symm
   | positive R D e =>
     have ih:=child
     exact ⟨fun T a σ => by simp only [build,subst,Tm.constLam_sub,ih.1],
       fun T w a σ => by simpa only [observe,subst,Tm.subst] using ih.2 T (.app .dd w e) a σ⟩
   | @negative b R U =>
     obtain ⟨ih,next⟩:=child
     constructor
     . intro T a σ
       simp only [build,Tm.subst,DataTail.send_sub,subst]
       rw [next.2]
       simp only [apply_sub,sub_ren,ren_sub,DataTail.sub_ren,DataTail.ren_sub,
         Tm.sub_ren,Tm.ren_sub,argSub_shift]
       rfl
     . intro T w a σ
       simp only [observe,subst,DataTail.read_sub,Tm.subst,ih.1,Bool.not_not]
lemma ren_build_observe {b} (R:DWrap S b):
    (∀ T a ρ,(R.build T a).rename ρ = (R.rename ρ).build (T.rename ρ) (a.rename (argRen b ρ))) /\
    (∀ T w a ρ,(R.observe T w a).rename ρ =
      (R.rename ρ).observe (T.rename ρ) (w.rename ρ) (a.rename (argRen (!b) ρ))):=by
  have vars (ρ:Nat -> Nat):R.subst (Tm.var ∘ ρ) = R.rename ρ:=by
    rw [← sub_ren]
    have h:=instRaise (R.rename ρ) (.var 0)
    rwa [sub_ren] at h
  have arg (c:Bool) (ρ:Nat -> Nat):argSub c (Tm.var ∘ ρ:SubEnv S) = Tm.var ∘ argRen c ρ:=by
    cases c <;> funext n <;> cases n <;> rfl
  exact ⟨fun T a ρ => by simpa only [vars,arg,Tm.sub_var_ren] using R.sub_build_observe.1 T a (Tm.var ∘ ρ),
    fun T w a ρ => by simpa only [vars,arg,Tm.sub_var_ren] using R.sub_build_observe.2 T w a (Tm.var ∘ ρ)⟩
lemma observe_converts {b} (R:DWrap S b) (T a:Tm S) {w w':Tm S}
    (h:Converts w w'):Converts (R.observe T w a) (R.observe T w' a):=by
  induction R generalizing w w' with
  | identity => simpa only [observe] using h.instantiate_right a
  | positive R D e ih => simpa only [observe] using ih (.app h (.refl _))
  | negative R U ih => simpa only [observe] using U.read_converts (Converts.app (l:=.dd) h (.refl (R.build T a)))
lemma observe_open {b} (R:DWrap S b) (T a v:Tm S):
    ((R.rename Nat.succ).observe (T.rename Nat.succ) (.var 0)
      (a.rename (argRen (!b) Nat.succ))).instantiate v = R.observe T v a:=by
  simp only [Tm.instantiate,(R.rename Nat.succ).sub_build_observe.2,
    instRaise,Tm.subst,Tm.single,Tm.sub_ren]
  have he:argSub (!b) (Tm.single v) ∘ argRen (!b) Nat.succ = Tm.var:=by
    cases b <;> funext n <;> cases n <;> rfl
  rw [he,Tm.sub_var]
  rw [show Tm.single v ∘ Nat.succ = Tm.var from rfl,Tm.sub_var]
end DWrap
end
universe u
variable {S:Type u} {P:Specification S}
namespace DWrap
abbrev build_ren {b} (R:DWrap S b) (T a:Tm S) (ρ:Nat -> Nat):=
  R.ren_build_observe.1 T a ρ
abbrev observe_ren {b} (R:DWrap S b) (T w a:Tm S) (ρ:Nat -> Nat):=
  R.ren_build_observe.2 T w a ρ
abbrev build_sub {b} (R:DWrap S b) (T a:Tm S) (σ:SubEnv S):=
  R.sub_build_observe.1 T a σ
abbrev observe_sub {b} (R:DWrap S b) (T w a:Tm S) (σ:SubEnv S):=
  R.sub_build_observe.2 T w a σ
end DWrap
namespace Tm
def compose (f g:Tm S):Tm S:=(f.rename (liftRen Nat.succ)).instantiate g
lemma compose_instantiate (f g a:Tm S):
    (f.compose g).instantiate a = f.instantiate (g.instantiate a):=by
  simp only [compose,instantiate,sub_sub,sub_ren]
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n => rfl
lemma compose_ren (f g:Tm S) (ρ:Nat -> Nat):
    (f.compose g).rename (liftRen ρ) =
      (f.rename (liftRen ρ)).compose (g.rename (liftRen ρ)):=by
  simp only [compose,← instRen,ren_comp]
  congr 2
  funext n
  cases n <;> rfl
end Tm
def DataMap (P:Specification S) (Γ:Ctx S) (γ:Modes)
    (T U f:Tm S):Prop:=
  Ty P (T :: Γ) f (U.rename Nat.succ) /\ Moded (modeCons .data γ) f .data
namespace DataMap
variable {Γ Δ:Ctx S} {γ δ:Modes} {T U f:Tm S} {s:S}
lemma apply (hf:DataMap P Γ γ T U f) {a:Tm S}
    (ha:Ty P Γ a T) (ma:Moded γ a .data):
    Ty P Γ (f.instantiate a) U /\ Moded γ (f.instantiate a) .data:=by
  exact ⟨by simpa only [Tm.instRaise] using hf.1.instantiate ha,
    hf.2.instantiate ma⟩
lemma rename (hf:DataMap P Γ γ T U f) (hT:Ty P Γ T (.sort s))
    (e:Emb P Γ γ Δ δ):
    DataMap P Δ δ (T.rename e.idx) (U.rename e.idx) (f.rename (Tm.liftRen e.idx)):=by
  constructor
  . simpa only [Emb.lift,Tm.ren_comp,show Tm.liftRen e.idx ∘ Nat.succ = Nat.succ ∘ e.idx from rfl] using (e.lift hT .data).typing hf.1
  . exact (e.lift hT .data).moded hf.2
end DataMap
namespace Setup.Family
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {T U Q f:Tm S} {s:S}
lemma compose (hQ:L.Family U Q) (hf:DataMap P Γ γ T U f)
    (hT:Ty P Γ T (.sort s)):L.Family T (Q.compose f):=by
  intro Δ δ e a ha ma
  have hd:=(hf.rename hT e).apply ha ma
  have hh:=hQ Δ δ e ((f.rename (Tm.liftRen e.idx)).instantiate a) hd.1 hd.2
  simpa only [Tm.compose_ren,Tm.compose_instantiate] using hh
end Setup.Family
namespace DWrap
def cancelFormula (b:Bool) (a q:Tm S):Tm S:=
  if b then a.instantiate q else q.instantiate a
lemma cancelFormula_swap (b:Bool) (a q:Tm S):
    cancelFormula (!b) a q = cancelFormula b q a:=by cases b <;> rfl
lemma negative_beta {b} (R:DWrap S b) (U:DataTail S) (T a q:Tm S):
    Converts ((R.negative U).observe T ((R.negative U).build T a) q)
      (U.read (U.send (R.observe T (R.build T q) a))):=by
  simp only [observe,build]
  apply U.read_converts
  have hh:=Reduces.converts (Relation.ReflTransGen.single (Beta.head .dd (R.apply T)
    ((U.rename Nat.succ).send ((R.rename Nat.succ).observe (T.rename Nat.succ) (.var 0)
      (a.rename (argRen (!b) Nat.succ)))) (R.build T q)))
  have he:((U.rename Nat.succ).send ((R.rename Nat.succ).observe (T.rename Nat.succ) (.var 0)
      (a.rename (argRen (!b) Nat.succ)))).instantiate (R.build T q) =
        U.send (R.observe T (R.build T q) a):=by
    simp only [Tm.instantiate,DataTail.send_sub,DataTail.instRaise]
    exact congrArg U.send (R.observe_open T a (R.build T q))
  exact he ▸ hh
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J:Set S} {b:Bool} {R:DWrap S b} {T:Tm S}
def Operations (L:Setup P Γ γ C) (R:DWrap S b) (T:Tm S):=
  (∀ a,L.DataArg b T a -> Ty P Γ (R.build T a) (R.apply T) /\ Moded γ (R.build T a) .data) /\
  (∀ w a,Ty P Γ w (R.apply T) -> Moded γ w .data -> L.DataArg (!b) T a -> L.Fml (R.observe T w a))
structure Retraction (L:Setup P Γ γ C) (R:DWrap S b) (T:Tm S):Prop where
  ops:Operations L R T
  law:∀ {a q},L.DataArg b T a -> L.DataArg (!b) T q ->
    EquivF P Γ γ (R.observe T (R.build T a) q) (cancelFormula b a q)
lemma paired (ops:Operations L R T) {a q} (ha:L.DataArg b T a) (hq:L.DataArg (!b) T q):
    L.Fml (R.observe T (R.build T a) q):=
  let hb:=ops.1 a ha; ops.2 _ q hb.1 hb.2 hq
lemma assemble (ops:Operations L R T) (law:∀ {a q},L.DataArg b T a -> L.DataArg (!b) T q ->
    L.Fml (R.observe T (R.build T a) q) ->
    EquivF P Γ γ (R.observe T (R.build T a) q) (cancelFormula b a q)):Retraction L R T:=
  ⟨ops,fun ha hq => law ha hq (paired ops ha hq)⟩
def Retains (P:Specification S) {b} (R:DWrap S b):=
  ∀ {Γ γ C} {L:Setup P Γ γ C} {I J T},Form L I J R -> SortAt P Γ T I ->
    Moded γ T .data -> Retraction L R T
lemma hereditary {b} (R:DWrap S b):Retains P R:=by
  refine @pathFold _ (Retains P) ?_ _ R
  intro b R child Γ γ C L I J T h hT mT
  obtain ⟨u,hu⟩:=L.triple.codomain.1
  induction h with
    | identity =>
      apply assemble
      . exact ⟨fun _ ha => by simpa only [build,apply,Setup.DataArg,Bool.false_eq_true,ite_false] using ha,fun _ _ hw mw ha => by simpa only [observe] using ha.instantiate hw mw⟩
      . intro a q ha hq goal
        simpa only [observe,build,cancelFormula,Bool.false_eq_true,ite_false] using EquivF.refl (γ:=γ) (goal.1 u hu)
    | inclusion h _ ih => exact ih child
    | @positive A J K b R h ht ih =>
      have inner:=child h hT mT
      have hd:=L.wits.sorted A ht.domain
      obtain ⟨r,hr⟩:=ht.product.1
      obtain ⟨s,hs,t,htt,hst⟩:=ht.output ▸ hr
      have arr:=(h.positive ht).sorted hT r hr
      apply assemble
      . constructor
        . intro a ha
          obtain ⟨hb,mb⟩:=inner.ops.1 a ha
          simpa only [build,apply,Label.result] using And.intro (hb.constLam (hd s hs) arr) ((L.wits.type_mode A ht.domain).constLam (l:=.dd) mb)
        . intro w q hw mw hq
          simpa only [observe] using inner.ops.2 _ q (hw.apply_arrow (L.wits.typed A ht.domain)) (.app mw (L.wits.value_mode A ht.domain)) hq
      . intro a q ha hq outer
        have hc:=R.observe_converts T q (Reduces.converts (Relation.ReflTransGen.single (positive_cancel .dd (L.wits.type A) (L.wits.value A) (R.build T a))))
        exact (inner.law ha hq).preconvert (outer.1 u hu) (by simpa only [observe,build] using hc)
    | @negative J B K b R U h ht hU ih =>
      have inner:=child.1 h hT mT
      obtain ⟨r,hr⟩:=ht.product.1
      obtain ⟨s,hs,t,htt,hst⟩:=ht.output ▸ hr
      have dom:=h.sorted hT s hs
      let d:=Emb.cons dom .data (γ:=γ)
      apply assemble
      . constructor
        . intro a ha
          have next:=child.2 (h.rename d) (T:=T.rename Nat.succ) (fun v hv => d.typing (hT v hv)) (d.moded mT)
          have body:=(hU.rename d).send_typed (next.ops.2 (.var 0) _ (by simpa only [d,Emb.cons,apply_ren] using Ty.var dom) (.var 0) (ha.rename d))
          simpa only [build,apply,Tm.arrow,d,Emb.cons,DataTail.car_ren,Label.result] using And.intro (Ty.abstraction (B:=U.car.rename Nat.succ) (by simpa only [d,Emb.cons,DataTail.car_ren] using body.1) ((h.negative ht hU).sorted hT r hr)) (Moded.lam (l:=.dd) (h.mode mT) body.2)
        . intro w a hw mw ha
          have hb:=inner.ops.1 a (by simpa only [Bool.not_not] using ha)
          simpa only [observe] using hU.read_formula (hw.apply_arrow hb.1) (.app mw hb.2)
      . intro a q ha hq outer
        rw [cancelFormula_swap]
        have hq':L.DataArg b T q:=by simpa only [Bool.not_not] using hq
        have mid:=paired inner.ops hq' ha
        exact ((hU.read_send mid).trans (inner.law hq' ha)).preconvert (outer.1 u hu) (R.negative_beta U T a q)
lemma sound (h:Form L I J R) {T:Tm S} (hT:SortAt P Γ T I)
    (mT:Moded γ T .data):Operations L R T:=
  (hereditary _ h hT mT).ops
lemma cancellation (h:Form L I J R) {T a q:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (ha:L.DataArg b T a) (hq:L.DataArg (!b) T q):
    EquivF P Γ γ (R.observe T (R.build T a) q) (cancelFormula b a q):=
  (hereditary _ h hT mT).law ha hq
end Form
def reading (rev:Bool) (R:DWrap S true) (T x y:Tm S):=
  if rev then R.observe T y x else R.observe T x y
def callback (rev:Bool) (R:DWrap S true) (T x:Tm S):=
  reading rev (R.rename Nat.succ) (T.rename Nat.succ) (x.rename Nat.succ) (.var 0)
lemma cbOpen (rev) (R:DWrap S true) (T x y:Tm S):
    (callback rev R T x).instantiate y = reading rev R T x y:=by
  cases rev <;> simp [callback,reading,Tm.instantiate,observe_sub,instRaise,
    Tm.sub_lift_single,argSub,Tm.subst,Tm.single]
lemma cbRen (rev) (R:DWrap S true) (T x:Tm S) (ρ:Nat -> Nat):
    (callback rev R T x).rename (Tm.liftRen ρ) = callback rev (R.rename ρ) (T.rename ρ) (x.rename ρ):=by
  cases rev <;> simp [callback,reading,observe_ren,ren_comp,Tm.ren_comp,argRen,Tm.rename] <;> rfl
lemma cbSub (rev) (R:DWrap S true) (T x:Tm S) (σ:SubEnv S):
    (callback rev R T x).subst (Tm.liftSub σ) = callback rev (R.subst σ) (T.subst σ) (x.subst σ):=by
  cases rev <;> simp [callback,reading,observe_sub,sub_ren,ren_sub,Tm.sub_ren,
    Tm.ren_sub,argSub,Tm.subst,Tm.liftSub] <;> rfl
def evalCallback (R:DWrap S true) (T w:Tm S):Tm S:=
  (R.rename Nat.succ).observe (T.rename Nat.succ) (w.rename Nat.succ) (.var 0)
lemma evalCallback_instantiate (R:DWrap S true) (T w a:Tm S):
    (R.evalCallback T w).instantiate a = R.observe T w a:=cbOpen false R T w a
lemma evalCallback_ren (R:DWrap S true) (T w:Tm S) (ρ:Nat -> Nat):
    (R.evalCallback T w).rename (Tm.liftRen ρ) =
      (R.rename ρ).evalCallback (T.rename ρ) (w.rename ρ):=cbRen false R T w ρ
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J:Set S} {R:DWrap S true}
lemma evalCallback_family (hR:Form L I J R) {T w:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (hw:Ty P Γ w (R.apply T)) (mw:Moded γ w .data):
    L.Family T (R.evalCallback T w):=by
  intro Δ δ e a ha ma
  rw [evalCallback_ren,evalCallback_instantiate]
  exact ((hR.rename e).sound (fun s hs => e.typing (hT s hs)) (e.moded mT)).2
    (w.rename e.idx) a (by simpa only [apply_ren] using e.typing hw) (e.moded mw) ⟨ha,ma⟩
end Form
def reencode (R R':DWrap S true) (T w:Tm S):Tm S:=
  R'.build T (R.evalCallback T w)
lemma reencode_ren (R R':DWrap S true) (T w:Tm S) (ρ:Nat -> Nat):
    (reencode R R' T w).rename ρ = reencode (R.rename ρ) (R'.rename ρ) (T.rename ρ) (w.rename ρ):=by
  simp only [reencode,build_ren,argRen,ite_true,evalCallback_ren]
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J K:Set S} {R R':DWrap S true}
lemma reencode_typed (hR:Form L I J R) (hR':Form L I K R') {T w:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (hw:Ty P Γ w (R.apply T)) (mw:Moded γ w .data):
    Ty P Γ (reencode R R' T w) (R'.apply T) /\ Moded γ (reencode R R' T w) .data:=
  (hR'.sound hT mT).1 _ (hR.evalCallback_family hT mT hw mw)
end Form
end DWrap
namespace Tm
lemma compose_sub (f g:Tm S) (σ:SubEnv S):
    (f.compose g).subst (liftSub σ) =
      (f.subst (liftSub σ)).compose (g.subst (liftSub σ)):=by
  simp only [compose,← instSub,sub_ren,ren_sub]
  congr 2
  funext n
  cases n with
  | zero => rfl
  | succ n => simp only [liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,liftSub,Function.comp_apply,ren_comp]; rfl
end Tm
namespace DWrap
lemma evalCallback_sub (R:DWrap S true) (T w:Tm S) (σ:SubEnv S):
    (R.evalCallback T w).subst (Tm.liftSub σ) =
      (R.subst σ).evalCallback (T.subst σ) (w.subst σ):=cbSub false R T w σ
lemma reencode_sub (R R':DWrap S true) (T w:Tm S) (σ:SubEnv S):
    (reencode R R' T w).subst σ = reencode (R.subst σ) (R'.subst σ) (T.subst σ) (w.subst σ):=by
  simp only [reencode,build_sub,argSub,ite_true,evalCallback_sub]
def reencodeBody (R R':DWrap S true) (T:Tm S):Tm S:=
  reencode (R.rename Nat.succ) (R'.rename Nat.succ) (T.rename Nat.succ) (.var 0)
lemma reencodeBody_instantiate (R R':DWrap S true) (T w:Tm S):
    (reencodeBody R R' T).instantiate w = reencode R R' T w:=by
  simp only [reencodeBody,Tm.instantiate,reencode_sub,instRaise,
    Tm.sub_lift_single,Tm.subst,Tm.single]
lemma reencodeBody_ren (R R':DWrap S true) (T:Tm S) (ρ:Nat -> Nat):
    (reencodeBody R R' T).rename (Tm.liftRen ρ) =
      reencodeBody (R.rename ρ) (R'.rename ρ) (T.rename ρ):=by
  simp only [reencodeBody,reencode_ren,ren_comp,Tm.ren_comp,Tm.rename,
    Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen]
  rfl
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J K:Set S} {R R':DWrap S true}
lemma reencode_map (hR:Form L I J R) (hR':Form L I K R') {T:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    {s:S} (hs:Ty P Γ (R.apply T) (.sort s)):
    DataMap P Γ γ (R.apply T) (R'.apply T) (reencodeBody R R' T):=by
  let e:=Emb.cons (γ:=γ) hs Mode.data
  have hh:=(hR.rename e).reencode_typed (hR'.rename e)
    (fun t ht => e.typing (hT t ht)) (e.moded mT)
    (by simpa only [e,Emb.cons,apply_ren] using Ty.var hs)
    (Moded.var (γ:=modeCons .data γ) 0)
  simpa only [DataMap,reencodeBody,e,Emb.cons,← apply_ren] using hh
lemma reencode_evaluation (hR:Form L I J R) (hR':Form L I K R') {T w a:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (hw:Ty P Γ w (R.apply T)) (mw:Moded γ w .data)
    (ha:Ty P Γ a T) (ma:Moded γ a .data):
    EquivF P Γ γ (R'.observe T (reencode R R' T w) a) (R.observe T w a):=by
  simpa only [reencode,cancelFormula,ite_true,evalCallback_instantiate] using
    hR'.cancellation hT mT (hR.evalCallback_family hT mT hw mw) ⟨ha,ma⟩
end Form
end DWrap
structure LogC (S:Type u) where
  bottom:Tm S
  into:PWrap S
  out:PWrap S
namespace LogC
variable (L:LogC S)
def rename (ρ:Nat -> Nat):LogC S:=⟨L.bottom.rename ρ,L.into.rename ρ,L.out.rename ρ⟩
def subst (σ:SubEnv S):LogC S:=⟨L.bottom.subst σ,L.into.subst σ,L.out.subst σ⟩
def imp (A B:Tm S):=L.out.apply (Tm.arrow .pp (L.into.apply A) B)
def neg (A:Tm S):=L.imp A L.bottom
def top:=L.imp L.bottom L.bottom
def conj (A B:Tm S):=L.neg (L.imp A (L.neg B))
def disj (A B:Tm S):=L.neg (L.conj (L.neg A) (L.neg B))
def iff (A B:Tm S):=L.conj (L.imp A B) (L.imp B A)
def cond (G A B:Tm S):=L.disj (L.conj G A) (L.conj (L.neg G) B)
def sign (b:Bool) (A:Tm S):=if b then A else L.neg A
lemma ren_comp (ρ τ:Nat -> Nat):(L.rename τ).rename ρ = L.rename (ρ ∘ τ):=by
  cases L; simp only [rename,Tm.ren_comp,PWrap.ren_comp]
lemma instRaise (a:Tm S):(L.rename Nat.succ).subst (Tm.single a) = L:=by
  cases L; simp only [rename,subst,Tm.sub_lift_single,PWrap.instRaise]
lemma ren_lift_instantiate (ρ:Nat -> Nat) (a:Tm S):
    ((L.rename Nat.succ).rename (Tm.liftRen ρ)).subst (Tm.single a) = L.rename ρ:=by
  rw [ren_comp]
  change (L.rename (Nat.succ ∘ ρ)).subst (Tm.single a) = _
  rw [← ren_comp]
  exact instRaise _ a
lemma imp_ren (A B:Tm S) (ρ:Nat -> Nat):
    (L.imp A B).rename ρ = (L.rename ρ).imp (A.rename ρ) (B.rename ρ):=by
  simp only [imp,PWrap.apply_ren,Tm.arrow_ren,rename]
lemma imp_sub (A B:Tm S) (σ:SubEnv S):
    (L.imp A B).subst σ = (L.subst σ).imp (A.subst σ) (B.subst σ):=by
  simp only [imp,PWrap.apply_sub,Tm.arrow_sub,subst]
lemma neg_ren (A:Tm S) (ρ:Nat -> Nat):
    (L.neg A).rename ρ = (L.rename ρ).neg (A.rename ρ):=by
  simp only [neg,imp_ren,rename]
lemma neg_sub (A:Tm S) (σ:SubEnv S):
    (L.neg A).subst σ = (L.subst σ).neg (A.subst σ):=by
  simp only [neg,imp_sub,subst]
lemma top_sub (σ:SubEnv S):L.top.subst σ = (L.subst σ).top:=by
  simp only [top,imp_sub,subst]
lemma conj_ren (A B:Tm S) (ρ:Nat -> Nat):
    (L.conj A B).rename ρ = (L.rename ρ).conj (A.rename ρ) (B.rename ρ):=by
  simp only [conj,neg_ren,imp_ren]
lemma conj_sub (A B:Tm S) (σ:SubEnv S):
    (L.conj A B).subst σ = (L.subst σ).conj (A.subst σ) (B.subst σ):=by
  simp only [conj,neg_sub,imp_sub]
lemma disj_ren (A B:Tm S) (ρ:Nat -> Nat):
    (L.disj A B).rename ρ = (L.rename ρ).disj (A.rename ρ) (B.rename ρ):=by
  simp only [disj,neg_ren,conj_ren]
lemma disj_sub (A B:Tm S) (σ:SubEnv S):
    (L.disj A B).subst σ = (L.subst σ).disj (A.subst σ) (B.subst σ):=by
  simp only [disj,neg_sub,conj_sub]
lemma iff_sub (A B:Tm S) (σ:SubEnv S):
    (L.iff A B).subst σ = (L.subst σ).iff (A.subst σ) (B.subst σ):=by
  simp only [iff,imp_sub,conj_sub]
lemma cond_ren (G A B:Tm S) (ρ:Nat -> Nat):
    (L.cond G A B).rename ρ = (L.rename ρ).cond (G.rename ρ) (A.rename ρ) (B.rename ρ):=by
  simp only [cond,conj_ren,disj_ren,neg_ren]
lemma cond_sub (G A B:Tm S) (σ:SubEnv S):
    (L.cond G A B).subst σ = (L.subst σ).cond (G.subst σ) (A.subst σ) (B.subst σ):=by
  simp only [cond,conj_sub,disj_sub,neg_sub]
lemma sign_sub (b:Bool) (A:Tm S) (σ:SubEnv S):
    (L.sign b A).subst σ = (L.subst σ).sign b (A.subst σ):=by
  cases b <;> simp only [sign,ite_false,ite_true,Bool.false_eq_true,neg_sub]
lemma sign_instRaise (b:Bool) (Q a:Tm S):
    ((L.rename Nat.succ).sign b Q).instantiate a = L.sign b (Q.instantiate a):=by
  simp only [Tm.instantiate,sign_sub,instRaise]
end LogC
namespace Setup
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C)
def code:LogC S:=⟨L.bottom,L.inCode,L.outCode⟩
lemma code_ren (e:Emb P Γ γ Δ δ):(L.rename e).code = L.code.rename e.idx:=rfl
lemma cond_formula {G A B:Tm S} (hG:L.Fml G) (hA:L.Fml A) (hB:L.Fml B):
    L.Fml (L.code.cond G A B):=
  L.disj_formula (L.conj_formula hG hA) (L.conj_formula (L.neg_formula hG) hB)
lemma sign_formula (b:Bool) {A:Tm S} (hA:L.Fml A):L.Fml (L.code.sign b A):=by
  cases b
  . exact L.neg_formula hA
  . exact hA
namespace Family
variable {L} {T Q Q':Tm S} {s:S}
lemma constant (hQ:L.Fml Q):L.Family T (Q.rename Nat.succ):=by
  intro Δ δ e a ha ma
  rw [Tm.ren_comp]
  rw [show Tm.liftRen e.idx ∘ Nat.succ = Nat.succ ∘ e.idx from rfl,← Tm.ren_comp]
  rw [Tm.instRaise]
  exact hQ.rename e
lemma impPoint (ha:L.Family T Q) (hb:L.Family T Q')
    {Δ δ} (e:Emb P Γ γ Δ δ) (a:Tm S)
    (ht:Ty P Δ a (T.rename e.idx)) (hm:Moded δ a .data):
    let inst:=fun R:Tm S => (R.rename (Tm.liftRen e.idx)).instantiate a
    let body:=inst ((L.code.rename Nat.succ).imp Q Q')
    (L.rename e).Fml body /\ (Transfer P Δ δ (inst Q) (inst Q') ↔ Prov P Δ δ body):=by
  dsimp only
  simp only [LogC.imp_ren,Tm.instantiate,LogC.imp_sub,LogC.ren_lift_instantiate]
  exact (L.rename e).impRule (ha _ _ e a ht hm) (hb _ _ e a ht hm)
lemma code_imp (ha:L.Family T Q) (hb:L.Family T Q'):
    L.Family T ((L.code.rename Nat.succ).imp Q Q'):=
  fun _ _ e a ht hm => (impPoint ha hb e a ht hm).1
lemma code_neg (hQ:L.Family T Q):L.Family T ((L.code.rename Nat.succ).neg Q):=
  hQ.code_imp (constant L.bottom_formula)
lemma code_sign (hQ:L.Family T Q) (b:Bool):L.Family T ((L.code.rename Nat.succ).sign b Q):=by
  cases b
  . exact hQ.code_neg
  . exact hQ
lemma code_conj (ha:L.Family T Q) (hb:L.Family T Q'):
    L.Family T ((L.code.rename Nat.succ).conj Q Q'):=
  (ha.code_imp hb.code_neg).code_neg
lemma code_disj (ha:L.Family T Q) (hb:L.Family T Q'):
    L.Family T ((L.code.rename Nat.succ).disj Q Q'):=
  (ha.code_neg.code_conj hb.code_neg).code_neg
lemma code_cond {G:Tm S} (hg:L.Family T G) (ha:L.Family T Q) (hb:L.Family T Q'):
    L.Family T ((L.code.rename Nat.succ).cond G Q Q'):=
  (hg.code_conj ha).code_disj (hg.code_neg.code_conj hb)
end Family
end Setup
namespace DWrap
def contraCallback (R:DWrap S true) (T t:Tm S):Tm S:=
  (R.rename Nat.succ).observe (T.rename Nat.succ) (.var 0) (t.rename Nat.succ)
lemma contraCallback_instantiate (R:DWrap S true) (T t f:Tm S):
    (R.contraCallback T t).instantiate f = R.observe T f t:=cbOpen true R T t f
lemma contraCallback_ren (R:DWrap S true) (T t:Tm S) (ρ:Nat -> Nat):
    (R.contraCallback T t).rename (Tm.liftRen ρ) =
      (R.rename ρ).contraCallback (T.rename ρ) (t.rename ρ):=cbRen true R T t ρ
lemma contraCallback_sub (R:DWrap S true) (T t:Tm S) (σ:SubEnv S):
    (R.contraCallback T t).subst (Tm.liftSub σ) =
      (R.subst σ).contraCallback (T.subst σ) (t.subst σ):=cbSub true R T t σ
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J:Set S} {R:DWrap S true}
lemma contraCallback_family (hR:Form L I J R) {T t:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (ht:Ty P Γ t T) (mt:Moded γ t .data):
    L.Family (R.apply T) (R.contraCallback T t):=by
  intro Δ δ e f hf mf
  rw [contraCallback_ren,contraCallback_instantiate]
  exact ((hR.rename e).sound (fun s hs => e.typing (hT s hs)) (e.moded mT)).2
    f (t.rename e.idx) (by simpa only [apply_ren] using hf) mf ⟨e.typing ht,e.moded mt⟩
end Form
end DWrap
end S_wpc_barendregt_geuvers_klop.Labelled
namespace FiniteClassical
inductive Premise (α:Type) where
  | fact:Fml α -> Premise α
  | equiv:Fml α -> Fml α -> Premise α
def Premise.form:Premise α -> Fml α
  | .fact f => f
  | .equiv f g => f.iff g
def Fml.cond (g f h:Fml α):=(g.conj f).disj (g.neg.conj h)
def allBits:(n:Nat) -> ((Fin n -> Bool) -> Bool) -> Bool
  | 0,k => k Fin.elim0
  | n+1,k => allBits n fun v => k (Fin.cons false v) && k (Fin.cons true v)
lemma allBits_sound {n} {k:(Fin n -> Bool) -> Bool} (h:allBits n k = true):
    ∀ v,k v = true:=by
  induction n with
  | zero => intro v; have e:v = Fin.elim0:=by funext i; exact i.elim0
            simpa only [e,allBits] using h
  | succ n ih =>
    intro v
    have hb:=Bool.and_eq_true_iff.mp (ih h (Fin.tail v))
    have e:Fin.cons (v 0) (Fin.tail v) = v:=by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    conv_lhs => rw [← e]
    cases v 0 <;> first | exact hb.1 | exact hb.2
end FiniteClassical
namespace S_wpc_barendregt_geuvers_klop.Labelled.Setup
open FiniteClassical
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
    {C:ProfileSet S} (L:Setup P Γ γ C) {n:Nat}
    (a:Fin n -> {x // L.Fml x})
def certPremise:Premise (Fin n) -> Prop
  | .fact f => Prov P Γ γ (L.interpret (fun i => (a i).val) f)
  | .equiv f g => EquivF P Γ γ (L.interpret (fun i => (a i).val) f) (L.interpret (fun i => (a i).val) g)
def certHyps:List (Premise (Fin n)) -> Prop
  | [] => True
  | p :: ps => L.certPremise a p /\ certHyps ps
lemma cert (ps:List (Premise (Fin n))) (f:FiniteClassical.Fml (Fin n))
    (check:allBits n (fun v => (FiniteClassical.Fml.chain (ps.map Premise.form) f).eval v) = true)
    (hs:L.certHyps a ps):Prov P Γ γ (L.interpret (fun i => (a i).val) f):=by
  apply L.propositional_consequence _ (fun i => (a i).property) _ _ (allBits_sound check)
  intro r hr
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  have hh:L.certPremise a p:=by
    clear check hr
    induction ps with
    | nil => cases hp
    | cons q qs ih => rcases List.mem_cons.mp hp with rfl | ht
                      . exact hs.1
                      . exact ih hs.2 ht
  cases p with
  | fact _ => exact hh
  | equiv _ _ => exact L.iff_of_equivalent (L.interpret_formula _ (fun i => (a i).property) _) (L.interpret_formula _ (fun i => (a i).property) _) hh
end S_wpc_barendregt_geuvers_klop.Labelled.Setup
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u
variable {S:Type u} {P:Specification S}
namespace Setup
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} (L:Setup P Γ γ C)
    {A B:Tm S}
lemma neg_equivalent (hA:L.Fml A) (hB:L.Fml B) (he:EquivF P Γ γ A B):
    EquivF P Γ γ (L.neg A) (L.neg B):=by
  apply L.equivalent_of_iff (L.neg_formula hA) (L.neg_formula hB)
  refine L.cert ![⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.atom 1)] (.iff (.neg (.atom 0)) (.neg (.atom 1))) rfl ⟨he,trivial⟩ <;> assumption
lemma sign_equivalent (b:Bool) (hA:L.Fml A) (hB:L.Fml B) (he:EquivF P Γ γ A B):
    EquivF P Γ γ (L.code.sign b A) (L.code.sign b B):=by
  cases b
  . exact L.neg_equivalent hA hB he
  . exact he
end Setup
inductive Change (S:Type u) where
  | keep | ren (ρ:Nat -> Nat) | sub (σ:SubEnv S)
inductive Fusion:Change S -> Change S -> Change S -> Prop where
  | rr (ρ τ):Fusion (.ren τ) (.ren ρ) (.ren (ρ ∘ τ))
  | sr (σ ρ):Fusion (.ren ρ) (.sub σ) (.sub (σ ∘ ρ))
  | rs (σ ρ):Fusion (.sub σ) (.ren ρ) (.sub (fun i => (σ i).rename ρ))
  | cancel (a):Fusion (.ren Nat.succ) (.sub (Tm.single a)) .keep
class CodeAction (S:outParam (Type u)) (A:Type u) where
  act:Change S -> A -> A
  fuse {i j k}:Fusion i j k -> ∀ x,act j (act i x) = act k x
open CodeAction (act fuse)
instance:CodeAction S (Tm S) where
  act
    | .keep,x => x
    | .ren ρ,x => x.rename ρ
    | .sub σ,x => x.subst σ
  fuse h x:=by cases h <;> first | apply Tm.ren_comp | apply Tm.sub_ren | apply Tm.ren_sub | apply Tm.sub_lift_single
instance:CodeAction S (PosWrap S) where
  act
    | .keep,x => x
    | .ren ρ,x => x.rename ρ
    | .sub σ,x => x.subst σ
  fuse h x:=by cases h <;> first | apply PosWrap.ren_comp | apply PosWrap.sub_ren | apply PosWrap.ren_sub | apply PosWrap.instRaise
instance:CodeAction S (PWrap S) where
  act
    | .keep,x => x
    | .ren ρ,x => x.rename ρ
    | .sub σ,x => x.subst σ
  fuse h x:=by cases h <;> first | apply PWrap.ren_comp | apply PWrap.sub_ren | apply PWrap.ren_sub | apply PWrap.instRaise
instance:CodeAction S (DataTail S) where
  act
    | .keep,x => x
    | .ren ρ,x => x.rename ρ
    | .sub σ,x => x.subst σ
  fuse h x:=by cases h <;> first | apply DataTail.ren_comp | apply DataTail.sub_ren | apply DataTail.ren_sub | apply DataTail.instRaise
instance:CodeAction S (DWrap S b) where
  act
    | .keep,x => x
    | .ren ρ,x => x.rename ρ
    | .sub σ,x => x.subst σ
  fuse h x:=by cases h <;> first | apply DWrap.ren_comp | apply DWrap.sub_ren | apply DWrap.ren_sub | apply DWrap.instRaise
lemma CodeAction.varRen [CodeAction S A] (x:A) (ρ:Nat -> Nat)
    (hk:CodeAction.act (.keep:Change S) x = x):
    CodeAction.act (.sub (Tm.var ∘ ρ)) x = CodeAction.act (.ren ρ) x:=by
  have idSub (y:A):CodeAction.act (.sub Tm.var) y = CodeAction.act (.keep:Change S) y:=
    (CodeAction.fuse (Fusion.sr (Tm.single (.var 0:Tm S)) Nat.succ) y).symm.trans
      (CodeAction.fuse (Fusion.cancel (.var 0:Tm S)) y)
  exact (CodeAction.fuse (Fusion.rs (S:=S) Tm.var ρ) x).symm.trans (congrArg (CodeAction.act (.ren ρ)) ((idSub x).trans hk))
@[simp] lemma Change.liftVar (ρ:Nat -> Nat):
    Tm.liftSub (Tm.var ∘ ρ:SubEnv S) = Tm.var ∘ Tm.liftRen ρ:=by
  funext n; cases n <;> rfl
instance:CodeAction S (LogC S) where
  act c x:=⟨CodeAction.act c x.bottom,CodeAction.act c x.into,CodeAction.act c x.out⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
@[simp] lemma LogC.changeVar (x:LogC S) (ρ:Nat -> Nat):
    x.subst (Tm.var ∘ ρ) = x.rename ρ:=CodeAction.varRen x ρ rfl
@[simp] lemma DWrap.changeVar (x:DWrap S b) (ρ:Nat -> Nat):
    x.subst (Tm.var ∘ ρ) = x.rename ρ:=CodeAction.varRen x ρ rfl
namespace Spine
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C}
abbrev Data (P:Specification S) (Γ:Ctx S) (γ:Modes) (t T:Tm S):=
  Ty P Γ t T /\ Moded γ t .data
structure Step (L:Setup P Γ γ C) (A B:Tm S):Prop where
  src:L.Fml A
  dst:L.Fml B
  cut:EquivF P Γ γ A B
variable {A B D:Tm S}
lemma Step.trans (f:Step L A B) (g:Step L B D):Step L A D:=by
  exact ⟨f.src,g.dst,f.cut.trans g.cut⟩
lemma Step.sign (f:Step L A B) (b:Bool):Step L (L.code.sign b A) (L.code.sign b B):=
  ⟨L.sign_formula b f.src,L.sign_formula b f.dst,L.sign_equivalent b f.src f.dst f.cut⟩
variable {W:DWrap S true} {I J:Set S} {T Q:Tm S}
lemma abstract (w:W.Form L I J) (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (q:L.Family T Q):Data P Γ γ (W.build T Q) (W.apply T) /\
    ∀ {a},Data P Γ γ a T -> Step L (W.observe T (W.build T Q) a) (Q.instantiate a):=by
  have f:=w.sound hT mT
  have v:=f.1 Q q
  exact ⟨v,fun a => ⟨f.2 _ _ v.1 v.2 a,q.instantiate a.1 a.2,w.cancellation hT mT q a⟩⟩
end Spine
structure PairC (S:Type u) where
  first:DWrap S true
  second:DWrap S true
instance:CodeAction S (PairC S) where
  act c x:=⟨CodeAction.act c x.first,CodeAction.act c x.second⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace PairC
variable (R:PairC S)
def rename (ρ:Nat -> Nat):PairC S:=⟨R.first.rename ρ,R.second.rename ρ⟩
def subst (σ:SubEnv S):PairC S:=⟨R.first.subst σ,R.second.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    R.subst (Tm.var ∘ ρ) = R.rename ρ:=CodeAction.varRen R ρ rfl
def car (T:Tm S):=R.second.apply (R.first.apply T)
def emb (L:LogC S) (b:Bool) (T t:Tm S):=
  R.second.build (R.first.apply T) ((L.rename Nat.succ).sign b (R.first.contraCallback T t))
def bit (L:LogC S) (T v:Tm S):=
  R.second.observe (R.first.apply T) v (R.first.build T (L.top.rename Nat.succ))
def eval (T v Q:Tm S):=R.second.observe (R.first.apply T) v (R.first.build T Q)
def recover (L:LogC S) (T v Q:Tm S):=
  L.cond (R.bit L T v) (R.eval T v Q) (L.neg (R.eval T v Q))
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) (I J K:Set S)
structure Form:Prop where
  first:R.first.Form L I J
  second:R.second.Form L J K
namespace Form
variable {R L I J K}
lemma rename (h:Form R L I J K) (e:Emb P Γ γ Δ δ):
    Form (R.rename e.idx) (L.rename e) I J K:=⟨h.first.rename e,h.second.rename e⟩
variable (h:Form R L I J K) {T t v Q:Tm S}
include h
lemma sorted (hT:SortAt P Γ T I):SortAt P Γ (R.car T) K:=h.second.sorted (h.first.sorted hT)
lemma mode (mT:Moded γ T .data):Moded γ (R.car T) .data:=h.second.mode (h.first.mode mT)
lemma emb_typed (hT:SortAt P Γ T I) (mT:Moded γ T .data) (b:Bool) (ht:Ty P Γ t T) (mt:Moded γ t .data):
    Spine.Data P Γ γ (R.emb L.code b T t) (R.car T):=
  (Spine.abstract h.second (h.first.sorted hT) (h.first.mode mT)
    ((h.first.contraCallback_family hT mT ht mt).code_sign b)).1
lemma eval_formula (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hv:Ty P Γ v (R.car T)) (mv:Moded γ v .data)
    (hQ:L.Family T Q):L.Fml (R.eval T v Q):=by
  have hb:=(h.first.sound hT mT).1 Q hQ
  exact (h.second.sound (h.first.sorted hT) (h.first.mode mT)).2 v _ hv mv hb
lemma bit_formula (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hv:Ty P Γ v (R.car T)) (mv:Moded γ v .data):
    L.Fml (R.bit L.code T v):=
  h.eval_formula hT mT hv mv (.constant L.top_formula)
lemma rec_formula (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hv:Ty P Γ v (R.car T)) (mv:Moded γ v .data)
    (hQ:L.Family T Q):L.Fml (R.recover L.code T v Q):=
  L.cond_formula (h.bit_formula hT mT hv mv) (h.eval_formula hT mT hv mv hQ)
    (L.neg_formula (h.eval_formula hT mT hv mv hQ))
lemma emb_step (hT:SortAt P Γ T I) (mT:Moded γ T .data) (b:Bool) (ht:Ty P Γ t T) (mt:Moded γ t .data)
    (hQ:L.Family T Q):
    Spine.Step L (R.eval T (R.emb L.code b T t) Q) (L.code.sign b (Q.instantiate t)):=by
  let f:=Spine.abstract h.first hT mT hQ
  have g:=Spine.abstract h.second (h.first.sorted hT) (h.first.mode mT)
    ((h.first.contraCallback_family hT mT ht mt).code_sign b)
  have e:=g.2 f.1
  rw [LogC.sign_instRaise,DWrap.contraCallback_instantiate] at e
  exact e.trans ((f.2 ⟨ht,mt⟩).sign b)
lemma emb_bit (hT:SortAt P Γ T I) (mT:Moded γ T .data) (b:Bool) (ht:Ty P Γ t T) (mt:Moded γ t .data):
    Prov P Γ γ (L.code.sign b (R.bit L.code T (R.emb L.code b T t))):=by
  have e:=h.emb_step hT mT b ht mt (.constant L.top_formula)
  have hb:=e.src
  have he:=e.cut
  simp only [Tm.instRaise] at he
  have hp:=L.top_intro
  cases b
  . change Prov P Γ γ (L.neg (R.bit L.code T (R.emb L.code false T t)))
    change EquivF P Γ γ (R.bit L.code T (R.emb L.code false T t)) (L.neg L.top) at he
    refine L.cert ![⟨_,?_⟩] [.equiv (.atom 0) (.neg .top),.fact .top] (.neg (.atom 0)) rfl ⟨he,hp,trivial⟩ <;> assumption
  . exact he.2.prove hp
section
variable (hT:SortAt P Γ T I) (mT:Moded γ T .data) (b:Bool)
    (ht:Ty P Γ t T) (mt:Moded γ t .data) (hQ:L.Family T Q)
include hT mT ht mt hQ
lemma recoveryStep:Spine.Step L (R.recover L.code T (R.emb L.code b T t) Q) (Q.instantiate t):=by
  have hv:=h.emb_typed hT mT b ht mt
  have hb:=h.bit_formula hT mT hv.1 hv.2
  have hqt:=hQ.instantiate ht mt
  have e:=h.emb_step hT mT b ht mt hQ
  have heval:=e.src
  have he:=e.cut
  have hp:=h.emb_bit hT mT b ht mt
  have fr:=h.rec_formula hT mT hv.1 hv.2 hQ
  refine ⟨fr,hqt,L.equivalent_of_iff fr hqt ?_⟩
  change Prov P Γ γ (L.iff (L.code.cond _ _ (L.neg _)) _)
  cases b
  . change EquivF P Γ γ _ (L.neg (Q.instantiate t)) at he
    change Prov P Γ γ (L.neg _) at hp
    refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.neg (.atom 1)),.fact (.neg (.atom 2))] (.iff (.cond (.atom 2) (.atom 0) (.neg (.atom 0))) (.atom 1)) rfl ⟨he,hp,trivial⟩ <;> assumption
  . change EquivF P Γ γ _ (Q.instantiate t) at he
    change Prov P Γ γ (R.bit L.code T (R.emb L.code true T t)) at hp
    refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.atom 1),.fact (.atom 2)] (.iff (.cond (.atom 2) (.atom 0) (.neg (.atom 0))) (.atom 1)) rfl ⟨he,hp,trivial⟩ <;> assumption
lemma emb_recovery:EquivF P Γ γ (R.recover L.code T (R.emb L.code b T t) Q) (Q.instantiate t):=
  (h.recoveryStep hT mT b ht mt hQ).cut
end
end Form
end PairC
structure ChanC (S:Type u) where
  logical:DWrap S true
  raw:DWrap S true
  predicate:DWrap S true
instance:CodeAction S (ChanC S) where
  act c x:=⟨CodeAction.act c x.logical,CodeAction.act c x.raw,CodeAction.act c x.predicate⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace ChanC
variable (R:ChanC S)
def rename (ρ:Nat -> Nat):ChanC S:=
  ⟨R.logical.rename ρ,R.raw.rename ρ,R.predicate.rename ρ⟩
def subst (σ:SubEnv S):ChanC S:=
  ⟨R.logical.subst σ,R.raw.subst σ,R.predicate.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    R.subst (Tm.var ∘ ρ) = R.rename ρ:=CodeAction.varRen R ρ rfl
def logTy (T:Tm S):=R.logical.apply T
def rawType (T:Tm S):=R.raw.apply T
def predTy (T:Tm S):=R.predicate.apply (R.raw.apply T)
def toRaw (T y:Tm S):=DWrap.reencode R.logical R.raw T y
def toLog (T c:Tm S):=DWrap.reencode R.raw R.logical T c
def round (T y:Tm S):=R.toLog T (R.toRaw T y)
def eval (T p y:Tm S):=R.predicate.observe (R.rawType T) p (R.toRaw T y)
def side (b:Bool) (T:Tm S):=if b then R.predTy T else R.logTy T
def readAt (b:Bool) (T a x:Tm S):=if b then R.eval T a x else R.eval T x a
def pred (T Q:Tm S):=
  R.predicate.build (R.rawType T) (Q.compose (DWrap.reencodeBody R.raw R.logical T))
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) (I J K H:Set S)
structure Form:Prop where
  logical:R.logical.Form L I J
  raw:R.raw.Form L I K
  predicate:R.predicate.Form L K H
namespace Form
variable {R L I J K H}
lemma rename (h:Form R L I J K H) (e:Emb P Γ γ Δ δ):
    Form (R.rename e.idx) (L.rename e) I J K H:=
  ⟨h.logical.rename e,h.raw.rename e,h.predicate.rename e⟩
variable (h:Form R L I J K H) {T y c p Q:Tm S}
include h
lemma logical_sorted (hT:SortAt P Γ T I):SortAt P Γ (R.logTy T) J:=h.logical.sorted hT
lemma raw_sorted (hT:SortAt P Γ T I):SortAt P Γ (R.rawType T) K:=h.raw.sorted hT
lemma predicate_sorted (hT:SortAt P Γ T I):SortAt P Γ (R.predTy T) H:=h.predicate.sorted (h.raw.sorted hT)
lemma logical_mode (mT:Moded γ T .data):Moded γ (R.logTy T) .data:=h.logical.mode mT
lemma raw_mode (mT:Moded γ T .data):Moded γ (R.rawType T) .data:=h.raw.mode mT
lemma predicate_mode (mT:Moded γ T .data):Moded γ (R.predTy T) .data:=h.predicate.mode (h.raw.mode mT)
lemma toRaw_typed (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data):
    Spine.Data P Γ γ (R.toRaw T y) (R.rawType T):=
  h.logical.reencode_typed h.raw hT mT hy my
lemma toLog_typed (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hc:Ty P Γ c (R.rawType T)) (mc:Moded γ c .data):
    Spine.Data P Γ γ (R.toLog T c) (R.logTy T):=
  h.raw.reencode_typed h.logical hT mT hc mc
lemma round_typed (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data):
    Spine.Data P Γ γ (R.round T y) (R.logTy T):=by
  have hh:=h.toRaw_typed hT mT hy my
  exact h.toLog_typed hT mT hh.1 hh.2
lemma eval_formula (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hp:Ty P Γ p (R.predTy T)) (mp:Moded γ p .data)
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data):
    L.Fml (R.eval T p y):=by
  have hh:=h.toRaw_typed hT mT hy my
  exact (h.predicate.sound (h.raw.sorted hT) (h.raw.mode mT)).2 p _ hp mp hh
lemma comprehend (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family (R.logTy T) Q)
    {s:S} (hs:Ty P Γ (R.rawType T) (.sort s)):
    (Spine.Data P Γ γ (R.pred T Q) (R.predTy T)) /\
      ∀ {y},Ty P Γ y (R.logTy T) -> Moded γ y .data ->
        EquivF P Γ γ (R.readAt true T (R.pred T Q) y) (Q.instantiate (R.round T y)):=by
  have cb:=hQ.compose (h.raw.reencode_map h.logical hT mT hs) hs
  have f:=Spine.abstract h.predicate (h.raw.sorted hT) (h.raw.mode mT) cb
  refine ⟨f.1,?_⟩
  intro y hy my
  simpa only [readAt,eval,pred,rawType,DWrap.cancelFormula,ite_true,Tm.compose_instantiate,
    DWrap.reencodeBody_instantiate,round,toLog] using
      (f.2 (h.toRaw_typed hT mT hy my)).cut
lemma pred_typed (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family (R.logTy T) Q)
    {s:S} (hs:Ty P Γ (R.rawType T) (.sort s)):
    Spine.Data P Γ γ (R.pred T Q) (R.predTy T):=
  (h.comprehend hT mT hQ hs).1
lemma primitive_round (hT:SortAt P Γ T I) (mT:Moded γ T .data) {a:Tm S}
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data)
    (ha:Ty P Γ a T) (ma:Moded γ a .data):
    EquivF P Γ γ (R.logical.observe T (R.round T y) a) (R.logical.observe T y a):=by
  have x:=h.toRaw_typed hT mT hy my
  exact (h.raw.reencode_evaluation h.logical hT mT x.1 x.2 ha ma).trans
    (h.logical.reencode_evaluation h.raw hT mT hy my ha ma)
lemma pred_evaluation (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family (R.logTy T) Q)
    {s:S} (hs:Ty P Γ (R.rawType T) (.sort s))
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data):
    EquivF P Γ γ (R.eval T (R.pred T Q) y) (Q.instantiate (R.round T y)):=
  (h.comprehend hT mT hQ hs).2 hy my
end Form
end ChanC
namespace LogC
variable (L:LogC S)
lemma sub_ren (σ:SubEnv S) (ρ:Nat -> Nat):
    (L.rename ρ).subst σ = L.subst (σ ∘ ρ):=
  CodeAction.fuse (Fusion.sr σ ρ) L
lemma ren_sub (σ:SubEnv S) (ρ:Nat -> Nat):
    (L.subst σ).rename ρ = L.subst (fun i => (σ i).rename ρ):=
  CodeAction.fuse (Fusion.rs σ ρ) L
end LogC
namespace PairC
variable (R:PairC S)
lemma ren_comp (ρ τ:Nat -> Nat):(R.rename τ).rename ρ = R.rename (ρ ∘ τ):=
  CodeAction.fuse (Fusion.rr ρ τ) R
lemma instRaise (a:Tm S):(R.rename Nat.succ).subst (Tm.single a) = R:=
  CodeAction.fuse (Fusion.cancel a) R
lemma sub_ren (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.rename ρ).subst σ = R.subst (σ ∘ ρ):=
  CodeAction.fuse (Fusion.sr σ ρ) R
lemma ren_sub (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.subst σ).rename ρ = R.subst (fun i => (σ i).rename ρ):=
  CodeAction.fuse (Fusion.rs σ ρ) R
lemma car_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.car T).rename ρ = (R.rename ρ).car (T.rename ρ):=by
  simp only [car,rename,DWrap.apply_ren]
lemma car_sub (T:Tm S) (σ:SubEnv S):
    (R.car T).subst σ = (R.subst σ).car (T.subst σ):=by
  simp only [car,subst,DWrap.apply_sub]
lemma emb_sub (L:LogC S) (b:Bool) (T t:Tm S) (σ:SubEnv S):
    (R.emb L b T t).subst σ = (R.subst σ).emb (L.subst σ) b (T.subst σ) (t.subst σ):=by
  simp only [emb,DWrap.build_sub,DWrap.apply_sub,DWrap.argSub,ite_true,
    LogC.sign_sub,LogC.sub_ren,LogC.ren_sub,
    DWrap.contraCallback_sub,subst]
  rfl
lemma eval_sub (T v Q:Tm S) (σ:SubEnv S):
    (R.eval T v Q).subst σ = (R.subst σ).eval (T.subst σ) (v.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [eval,DWrap.observe_sub,DWrap.build_sub,DWrap.apply_sub,
    DWrap.argSub,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,subst]
abbrev eval_ren (T v Q:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.eval_sub T v Q (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma bit_sub (L:LogC S) (T v:Tm S) (σ:SubEnv S):
    (R.bit L T v).subst σ = (R.subst σ).bit (L.subst σ) (T.subst σ) (v.subst σ):=by
  change (R.eval T v (L.top.rename Nat.succ)).subst σ = _
  rw [eval_sub,Tm.sub_ren]
  change _ = (R.subst σ).eval _ _ ((L.subst σ).top.rename Nat.succ)
  rw [← LogC.top_sub,Tm.ren_sub]
  rfl
abbrev bit_ren (L:LogC S) (T v:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.bit_sub L T v (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma rec_ren (L:LogC S) (T v Q:Tm S) (ρ:Nat -> Nat):
    (R.recover L T v Q).rename ρ = (R.rename ρ).recover (L.rename ρ) (T.rename ρ) (v.rename ρ) (Q.rename (Tm.liftRen ρ)):=by
  simp only [recover,LogC.cond_ren,LogC.neg_ren,bit_ren,eval_ren]
lemma rec_sub (L:LogC S) (T v Q:Tm S) (σ:SubEnv S):
    (R.recover L T v Q).subst σ = (R.subst σ).recover (L.subst σ) (T.subst σ) (v.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [recover,LogC.cond_sub,LogC.neg_sub,bit_sub,eval_sub]
def bitBody (L:LogC S) (T:Tm S):Tm S:=
  (R.rename Nat.succ).bit (L.rename Nat.succ) (T.rename Nat.succ) (.var 0)
def recBody (L:LogC S) (T Q:Tm S):Tm S:=
  (R.rename Nat.succ).recover (L.rename Nat.succ) (T.rename Nat.succ) (.var 0) (Q.rename (Tm.liftRen Nat.succ))
lemma bitBody_instantiate (L:LogC S) (T v:Tm S):
    (R.bitBody L T).instantiate v = R.bit L T v:=by
  simp only [bitBody,Tm.instantiate,bit_sub,instRaise,LogC.instRaise,
    Tm.sub_lift_single,Tm.subst,Tm.single]
lemma recBody_instantiate (L:LogC S) (T Q v:Tm S):
    (R.recBody L T Q).instantiate v = R.recover L T v Q:=by
  simp only [recBody,Tm.instantiate,rec_sub,instRaise,LogC.instRaise,
    Tm.sub_lift_single,Tm.subst,Tm.single]
  congr 1
  rw [Tm.sub_ren]
  have he:Tm.liftSub (Tm.single v) ∘ Tm.liftRen Nat.succ = Tm.var:=by
    funext n; cases n <;> rfl
  rw [he,Tm.sub_var]
lemma bitBody_ren (L:LogC S) (T:Tm S) (ρ:Nat -> Nat):
    (R.bitBody L T).rename (Tm.liftRen ρ) = (R.rename ρ).bitBody (L.rename ρ) (T.rename ρ):=by
  simp only [bitBody,bit_ren,ren_comp,LogC.ren_comp,Tm.ren_comp,Tm.rename]
  rfl
lemma recBody_ren (L:LogC S) (T Q:Tm S) (ρ:Nat -> Nat):
    (R.recBody L T Q).rename (Tm.liftRen ρ) =
      (R.rename ρ).recBody (L.rename ρ) (T.rename ρ) (Q.rename (Tm.liftRen ρ)):=by
  simp only [recBody,rec_ren,ren_comp,LogC.ren_comp,Tm.ren_comp,Tm.rename]
  congr 1
  congr 1
  funext n; cases n <;> rfl
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J K:Set S} {R:PairC S}
lemma bitBody_family (h:R.Form L I J K) {T:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data):L.Family (R.car T) (R.bitBody L.code T):=by
  intro Δ δ e v hv mv
  rw [bitBody_ren,bitBody_instantiate]
  exact (h.rename e).bit_formula (fun s hs => e.typing (hT s hs)) (e.moded mT)
    (by simpa only [car_ren] using hv) mv
lemma recBody_family (h:R.Form L I J K) {T Q:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family T Q):
    L.Family (R.car T) (R.recBody L.code T Q):=by
  intro Δ δ e v hv mv
  rw [recBody_ren,recBody_instantiate]
  exact (h.rename e).rec_formula (fun s hs => e.typing (hT s hs)) (e.moded mT)
    (by simpa only [car_ren] using hv) mv (hQ.rename e)
end Form
abbrev Word:Nat -> Type
  | 0 => Unit
  | n+1 => Bool × Word n
def layer (R:PairC S) (T:Tm S):SubEnv S
  | 0 => T
  | n+1 => R.car (layer R T n)
def addr (R:PairC S) (L:LogC S) (T t:Tm S):(n:Nat) -> Word n -> Tm S
  | 0,_ => t
  | n+1,(b,i) => R.emb L b (layer R T n) (addr R L T t n i)
def Form.wireTag (q:Fin 9):Word 4:=(q.val.testBit 0,q.val.testBit 1,q.val.testBit 2,q.val.testBit 3,())
lemma layer_sub (T:Tm S) (n) (σ:SubEnv S):
    (R.layer T n).subst σ = (R.subst σ).layer (T.subst σ) n:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [layer,car_sub,ih]
abbrev layer_ren (T:Tm S) (n) (ρ:Nat -> Nat):=
  (by have h:=(R.layer_sub T n (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma addr_sub (L:LogC S) (T t:Tm S) (n) (i:Word n) (σ:SubEnv S):
    (R.addr L T t n i).subst σ = (R.subst σ).addr (L.subst σ) (T.subst σ) (t.subst σ) n i:=by
  induction n with
  | zero => rfl
  | succ n ih => simp only [addr,emb_sub,layer_sub,ih]
abbrev addr_ren (L:LogC S) (T t:Tm S) (n) (i:Word n) (ρ:Nat -> Nat):=
  (by have h:=(R.addr_sub L T t n i (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
abbrev Datum (P:Specification S) (Γ:Ctx S) (γ:Modes) (T:Tm S):={t:Tm S // Ty P Γ t T /\ Moded γ t .data}
namespace Form
variable {R} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J:Set S}
    (h:R.Form L I J I)
include h
lemma layer_sorted {T:Tm S} (hT:SortAt P Γ T I) (n:Nat):SortAt P Γ (R.layer T n) I:=by
  induction n with
  | zero => exact hT
  | succ n ih => exact h.sorted ih
lemma layer_mode {T:Tm S} (mT:Moded γ T .data) (n:Nat):Moded γ (R.layer T n) .data:=by
  induction n with
  | zero => exact mT
  | succ n ih => exact h.mode ih
lemma addrOK {T:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data) (t:Datum P Γ γ T) (n) (i:Word n):
    Spine.Data P Γ γ (R.addr L.code T t n i) (R.layer T n):=by
  induction n with
  | zero => exact t.2
  | succ n ih => exact h.emb_typed (h.layer_sorted hT n) (h.layer_mode mT n) i.1 (ih i.2).1 (ih i.2).2
end Form
end PairC
def queryTag (t:Fin 8):Fin 9:=⟨t.val+1,by omega⟩
namespace PairC
variable (R:PairC S)
def big (T:Tm S):=R.layer T 4
def bpType (T:Tm S):=R.first.apply (R.big T)
def paramType (T:Tm S):=R.second.apply (R.bpType T)
def tagged (L:LogC S) (q:Fin 9) (T t:Tm S):=R.addr L T t 4 (Form.wireTag q)
def switchBody (L:LogC S) (T Q F:Tm S):=
  (L.rename Nat.succ).cond (R.bitBody L T) (R.recBody L T Q) (R.recBody L T F)
def switchPred (L:LogC S) (T Q F:Tm S):=
  R.first.build (R.car T) (R.switchBody L T Q F)
def tree (R:PairC S) (L:LogC S) (T:Tm S):(n:Nat) -> (Word n -> Tm S) -> Tm S
  | 0,f => R.first.build T (f ())
  | n+1,f =>
              let B:=layer R T n
              R.switchPred L B (R.first.evalCallback B (tree R L T n (fun i => f (true,i))))
                (R.first.evalCallback B (tree R L T n (fun i => f (false,i))))
def embedBody (L:LogC S) (q:Fin 9) (T:Tm S):=
  (R.rename Nat.succ).tagged (L.rename Nat.succ) q (T.rename Nat.succ) (.var 0)
lemma tagged_ren (L:LogC S) (q:Fin 9) (T t:Tm S) (ρ:Nat -> Nat):
    (R.tagged L q T t).rename ρ = (R.rename ρ).tagged (L.rename ρ) q (T.rename ρ) (t.rename ρ):=
  R.addr_ren L T t 4 _ ρ
lemma tagged_sub (L:LogC S) (q:Fin 9) (T t:Tm S) (σ:SubEnv S):
    (R.tagged L q T t).subst σ = (R.subst σ).tagged (L.subst σ) q (T.subst σ) (t.subst σ):=
  R.addr_sub L T t 4 _ σ
lemma embedBody_instantiate (L:LogC S) (q:Fin 9) (T t:Tm S):
    (R.embedBody L q T).instantiate t = R.tagged L q T t:=by
  simp only [embedBody,Tm.instantiate,tagged_sub,instRaise,LogC.instRaise,
    Tm.sub_lift_single,Tm.subst,Tm.single]
lemma embedBody_ren (L:LogC S) (q:Fin 9) (T:Tm S) (ρ:Nat -> Nat):
    (R.embedBody L q T).rename (Tm.liftRen ρ) = (R.rename ρ).embedBody (L.rename ρ) q (T.rename ρ):=by
  simp only [embedBody,tagged_ren,ren_comp,LogC.ren_comp,Tm.ren_comp,Tm.rename]
  rfl
namespace Form
variable {R} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J H:Set S} (h:R.Form L I J I)
    {U:DWrap S true} (hU:U.Form L I H)
include h
lemma tagged_typed {T c:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (q:Fin 9) (hc:Ty P Γ c T) (mc:Moded γ c .data):
    Spine.Data P Γ γ (R.tagged L.code q T c) (R.big T):=
  h.addrOK hT mT ⟨c,hc,mc⟩ 4 _
lemma bp_sorted {T:Tm S} (hT:SortAt P Γ T I):SortAt P Γ (R.bpType T) J:=
  h.first.sorted (h.layer_sorted hT 4)
lemma bp_mode {T:Tm S} (mT:Moded γ T .data):Moded γ (R.bpType T) .data:=
  h.first.mode (h.layer_mode mT 4)
lemma param_sorted {T:Tm S} (hT:SortAt P Γ T I):SortAt P Γ (R.paramType T) I:=
  h.second.sorted (h.bp_sorted hT)
lemma param_mode {T:Tm S} (mT:Moded γ T .data):Moded γ (R.paramType T) .data:=
  h.second.mode (h.bp_mode mT)
include hU
omit hU in
 lemma embedBody_map {T:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (q:Fin 9) {s:S} (hs:Ty P Γ T (.sort s)):
    DataMap P Γ γ T (R.big T) (R.embedBody L.code q T):=by
  let e:Emb P Γ γ (T :: Γ) (modeCons .data γ):=Emb.cons hs Mode.data
  have hh:=(h.rename e).tagged_typed (fun s hs => e.typing (hT s hs)) (e.moded mT) q (Ty.var hs) (.var 0)
  simpa only [DataMap,embedBody,Setup.code_ren,big,layer_ren,e,Emb.cons] using hh
end Form
end PairC
namespace DWrap
lemma apply_converts {b:Bool} (R:DWrap S b) {A B:Tm S}
    (h:Converts A B):Converts (R.apply A) (R.apply B):=by
  induction R with
  | identity => exact h
  | positive R D e ih => exact .pi (.refl _) (ih.rename Nat.succ)
  | negative R U ih => exact .pi ih (.refl _)
end DWrap
structure ProbeC (S:Type u) where
  seed:S
  initialParity:Bool
  initial:DWrap S initialParity
  raw:DWrap S true
  back:DWrap S true
  funPath:DWrap S false
  lifting:PosWrap S
  tail:DataTail S
instance:CodeAction S (ProbeC S) where
  act c x:=⟨x.seed,x.initialParity,CodeAction.act c x.initial,CodeAction.act c x.raw,CodeAction.act c x.back,CodeAction.act c x.funPath,CodeAction.act c x.lifting,CodeAction.act c x.tail⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace ProbeC
variable (R:ProbeC S)
def rename (ρ:Nat -> Nat):ProbeC S:=
  ⟨R.seed,R.initialParity,R.initial.rename ρ,R.raw.rename ρ,R.back.rename ρ,
    R.funPath.rename ρ,R.lifting.rename ρ,R.tail.rename ρ⟩
def subst (σ:SubEnv S):ProbeC S:=
  ⟨R.seed,R.initialParity,R.initial.subst σ,R.raw.subst σ,R.back.subst σ,
    R.funPath.subst σ,R.lifting.subst σ,R.tail.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    R.subst (Tm.var ∘ ρ) = R.rename ρ:=CodeAction.varRen R ρ rfl
def doubled:PairC S:=⟨R.back,R.raw⟩
def rawType (A:Tm S):=R.raw.apply (R.initial.apply A)
def paramType (A:Tm S):=R.doubled.paramType (R.rawType A)
def singleType (A:Tm S):=R.doubled.car (R.doubled.car (R.paramType A))
def funType (A:Tm S):=Tm.arrow .dd (R.singleType A) R.tail.car
def domain:=R.lifting.apply (.sort R.seed)
def body:=(R.funPath.rename Nat.succ).apply
  ((R.rename Nat.succ).funType ((R.lifting.rename Nat.succ).project (.var 0)))
def car:=Tm.pi .dd R.domain R.body
lemma doubled_sub (σ:SubEnv S):(R.subst σ).doubled = R.doubled.subst σ:=rfl
lemma rawType_ren (A:Tm S) (ρ:Nat -> Nat):
    (R.rawType A).rename ρ = (R.rename ρ).rawType (A.rename ρ):=by
  simp only [rawType,rename,DWrap.apply_ren]
lemma rawType_sub (A:Tm S) (σ:SubEnv S):
    (R.rawType A).subst σ = (R.subst σ).rawType (A.subst σ):=by
  simp only [rawType,subst,DWrap.apply_sub]
lemma paramType_sub (A:Tm S) (σ:SubEnv S):
    (R.paramType A).subst σ = (R.subst σ).paramType (A.subst σ):=by
  simp only [paramType,PairC.paramType,PairC.bpType,PairC.big,
    DWrap.apply_sub,PairC.layer_sub,rawType_sub,doubled,subst,PairC.subst]
abbrev paramType_ren (A:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.paramType_sub A (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma singleType_sub (A:Tm S) (σ:SubEnv S):
    (R.singleType A).subst σ = (R.subst σ).singleType (A.subst σ):=by
  simp only [singleType,PairC.car_sub,paramType_sub,doubled_sub]
abbrev singleType_ren (A:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.singleType_sub A (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma funType_sub (A:Tm S) (σ:SubEnv S):
    (R.funType A).subst σ = (R.subst σ).funType (A.subst σ):=by
  simp only [funType,Tm.arrow_sub,singleType_sub,DataTail.car_sub,subst]
abbrev funType_ren (A:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.funType_sub A (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma instRaise (a:Tm S):(R.rename Nat.succ).subst (Tm.single a) = R:=
  CodeAction.fuse (Fusion.cancel a) R
lemma body_instantiate (a:Tm S):
    R.body.instantiate a = R.funPath.apply (R.funType (R.lifting.project a)):=by
  simp only [body,Tm.instantiate,DWrap.apply_sub,funType_sub,
    PosWrap.project_sub,Tm.subst,Tm.single,DWrap.instRaise,
    PosWrap.instRaise,instRaise]
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  (L:Setup P Γ γ C) (I J k p n g:Set S)
structure Form:Prop where
  mainTriple:ProfileTriple P I J k
  funTriple:ProfileTriple P p n g
  ax:(AxProfile P R.seed).Nonempty
  initial:R.initial.Form L {R.seed} k
  raw:R.raw.Form L k p
  back:R.back.Form L p k
  funPath:R.funPath.Form L g J
  lifting:R.lifting.Form L.wits (AxProfile P R.seed) I
  tail:R.tail.Form L n
namespace Form
variable {R L I J k p n g} (h:R.Form L I J k p n g)
include h
lemma rename {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ):
    (R.rename e.idx).Form (L.rename e) I J k p n g:=
  ⟨h.mainTriple,h.funTriple,h.ax,h.initial.rename e,h.raw.rename e,h.back.rename e,
    h.funPath.rename e,h.lifting.rename e,h.tail.rename e⟩
omit h in
lemma seed_sorted (_h:R.Form L I J k p n g):SortAt P Γ (.sort R.seed) (AxProfile P R.seed):=by
  obtain ⟨s,hs⟩:=L.triple.codomain.1
  exact fun t ht => Ty.sort_of_valid (L.bottom_formula.1 s hs).valid ht
lemma domain_sorted:SortAt P Γ R.domain I:=h.lifting.sorted h.seed_sorted
lemma domain_mode:Moded γ R.domain .data:=h.lifting.modes.1 _ (.sort _)
lemma raw_sorted {A:Tm S} (ha:Ty P Γ A (.sort R.seed)):
    SortAt P Γ (R.rawType A) p:=h.raw.sorted (h.initial.sorted (fun s hs => by cases hs; exact ha))
lemma raw_mode {A:Tm S} (ma:Moded γ A .data):Moded γ (R.rawType A) .data:=
  h.raw.mode (h.initial.mode ma)
lemma pairFormed:R.doubled.Form L p k p:=⟨h.back,h.raw⟩
lemma param_sorted {A:Tm S} (ha:Ty P Γ A (.sort R.seed)):
    SortAt P Γ (R.paramType A) p:=h.pairFormed.param_sorted (h.raw_sorted ha)
lemma param_mode {A:Tm S} (ma:Moded γ A .data):Moded γ (R.paramType A) .data:=
  h.pairFormed.param_mode (h.raw_mode ma)
lemma single_sorted {A:Tm S} (ha:Ty P Γ A (.sort R.seed)):
    SortAt P Γ (R.singleType A) p:=h.pairFormed.sorted (h.pairFormed.sorted (h.param_sorted ha))
lemma single_mode {A:Tm S} (ma:Moded γ A .data):Moded γ (R.singleType A) .data:=
  h.pairFormed.mode (h.pairFormed.mode (h.param_mode ma))
lemma fun_sorted {A:Tm S} (ha:Ty P Γ A (.sort R.seed)):
    SortAt P Γ (R.funType A) g:=
  (h.single_sorted ha).arrow h.tail.carSort .dd (by rw [h.funTriple.output])
lemma fun_mode {A:Tm S} (ma:Moded γ A .data):Moded γ (R.funType A) .data:=
  (h.single_mode ma).arrow h.tail.carMode
lemma body_sorted {s:S} (hs:Ty P Γ R.domain (.sort s)):
    SortAt P (R.domain :: Γ) R.body J:=by
  let e:Emb P Γ γ (R.domain :: Γ) (modeCons .data γ):=Emb.cons hs .data
  have hh:=h.rename e
  have hp:Ty P (R.domain :: Γ) ((R.lifting.rename Nat.succ).project (.var 0)) (.sort R.seed):=
    (hh.lifting.typed hh.seed_sorted).2 _ (by
      simpa only [domain,PosWrap.apply_ren,Tm.rename,e,Emb.cons,ProbeC.rename] using Ty.var hs)
  exact hh.funPath.sorted (hh.fun_sorted hp)
lemma body_mode {s:S} (hs:Ty P Γ R.domain (.sort s)):
    Moded (modeCons .data γ) R.body .data:=by
  let e:Emb P Γ γ (R.domain :: Γ) (modeCons .data γ):=Emb.cons hs .data
  have hh:=h.rename e
  exact hh.funPath.mode (hh.fun_mode (hh.lifting.modes.2.2 _ (.var 0)))
lemma carSort:SortAt P Γ R.car k:=by
  intro r hr
  obtain ⟨s,hs,t,ht,hst⟩:=h.mainTriple.output ▸ hr
  exact Ty.product (h.domain_sorted s hs) (h.body_sorted (h.domain_sorted s hs) t ht) hst
lemma carMode:Moded γ R.car .data:=by
  obtain ⟨s,hs⟩:=h.mainTriple.domain.1
  exact .pi h.domain_mode (h.body_mode (h.domain_sorted s hs))
end Form
end ProbeC
end S_wpc_barendregt_geuvers_klop.Labelled
namespace S_wpc_barendregt_geuvers_klop
namespace IsComponent
variable {V:Type*} {E:V -> V -> Bool -> Prop} {C:Set V}
lemma matched_return (hC:IsComponent E C) {v w:V} {b:Bool}
    (hv:v ∈ C) (hw:w ∈ C) (hp:SignedPath E v w b):SignedPath E w v b:=by
  by_cases ho:SignedPath E v v true
  . exact hC.all_parities hv ho hw hv b
  . exact hC.return_parity hv hw hp ho
end IsComponent
end S_wpc_barendregt_geuvers_klop
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u}
namespace ChanC
variable (R:ChanC S)
lemma ren_comp (ρ τ:Nat -> Nat):(R.rename τ).rename ρ = R.rename (ρ ∘ τ):=
  CodeAction.fuse (Fusion.rr ρ τ) R
lemma instRaise (a:Tm S):(R.rename Nat.succ).subst (Tm.single a) = R:=
  CodeAction.fuse (Fusion.cancel a) R
lemma logTy_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.logTy T).rename ρ = (R.rename ρ).logTy (T.rename ρ):=by
  simp only [logTy,rename,DWrap.apply_ren]
lemma logTy_sub (T:Tm S) (σ:SubEnv S):
    (R.logTy T).subst σ = (R.subst σ).logTy (T.subst σ):=by
  simp only [logTy,subst,DWrap.apply_sub]
lemma rawType_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.rawType T).rename ρ = (R.rename ρ).rawType (T.rename ρ):=by
  simp only [rawType,rename,DWrap.apply_ren]
lemma rawType_sub (T:Tm S) (σ:SubEnv S):
    (R.rawType T).subst σ = (R.subst σ).rawType (T.subst σ):=by
  simp only [rawType,subst,DWrap.apply_sub]
lemma predTy_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.predTy T).rename ρ = (R.rename ρ).predTy (T.rename ρ):=by
  simp only [predTy,rename,DWrap.apply_ren]
lemma predTy_sub (T:Tm S) (σ:SubEnv S):
    (R.predTy T).subst σ = (R.subst σ).predTy (T.subst σ):=by
  simp only [predTy,subst,DWrap.apply_sub]
lemma toRaw_ren (T y:Tm S) (ρ:Nat -> Nat):
    (R.toRaw T y).rename ρ = (R.rename ρ).toRaw (T.rename ρ) (y.rename ρ):=by
  simp only [toRaw,DWrap.reencode_ren,rename]
lemma toRaw_sub (T y:Tm S) (σ:SubEnv S):
    (R.toRaw T y).subst σ = (R.subst σ).toRaw (T.subst σ) (y.subst σ):=by
  simp only [toRaw,DWrap.reencode_sub,subst]
lemma toLog_ren (T c:Tm S) (ρ:Nat -> Nat):
    (R.toLog T c).rename ρ = (R.rename ρ).toLog (T.rename ρ) (c.rename ρ):=by
  simp only [toLog,DWrap.reencode_ren,rename]
lemma round_ren (T y:Tm S) (ρ:Nat -> Nat):
    (R.round T y).rename ρ = (R.rename ρ).round (T.rename ρ) (y.rename ρ):=by
  simp only [round,toRaw_ren,toLog_ren]
lemma eval_sub (T p y:Tm S) (σ:SubEnv S):
    (R.eval T p y).subst σ = (R.subst σ).eval (T.subst σ) (p.subst σ) (y.subst σ):=by
  simp only [eval,DWrap.observe_sub,rawType_sub,toRaw_sub,subst,
    DWrap.argSub,Bool.not_true,Bool.false_eq_true,ite_false]
end ChanC
namespace ChanC
variable (R:ChanC S)
def reader (b:Bool) (T a:Tm S):=(R.rename Nat.succ).readAt b (T.rename Nat.succ) (a.rename Nat.succ) (.var 0)
def agree (b:Bool) (L:LogC S) (T a c:Tm S):=
  (L.rename Nat.succ).iff (R.reader b T a) (R.reader b T c)
lemma reader_sub (b) (T a:Tm S) (σ:SubEnv S):
    (R.reader b T a).subst (Tm.liftSub σ) = (R.subst σ).reader b (T.subst σ) (a.subst σ):=by
  cases b <;> simp only [reader,readAt,ite_true,Bool.false_eq_true,ite_false,eval_sub,subst,rename,
    DWrap.sub_ren,DWrap.ren_sub,Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub] <;> rfl
lemma reader_beta (b) (T a x:Tm S):(R.reader b T a).instantiate x = R.readAt b T a x:=by
  cases b <;> simp only [reader,readAt,ite_true,Bool.false_eq_true,ite_false,Tm.instantiate,eval_sub,
    instRaise,Tm.sub_lift_single,Tm.subst,Tm.single]
lemma agree_sub (b) (L:LogC S) (T a c:Tm S) (σ:SubEnv S):
    (R.agree b L T a c).subst (Tm.liftSub σ) = (R.subst σ).agree b (L.subst σ) (T.subst σ) (a.subst σ) (c.subst σ):=by
  simp only [agree,LogC.iff_sub,reader_sub,LogC.subst,LogC.rename,
    PWrap.sub_ren,PWrap.ren_sub,Tm.sub_ren,Tm.ren_sub]
  rfl
abbrev agree_ren (b) (L:LogC S) (T a c:Tm S) (ρ:Nat -> Nat):=(by have h:=(R.agree_sub b L T a c (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma agree_beta (b) (L:LogC S) (T a c x:Tm S):
    (R.agree b L T a c).instantiate x = L.iff (R.readAt b T a x) (R.readAt b T c x):=by
  change ((L.rename Nat.succ).iff _ _).subst (Tm.single x) = _
  rw [LogC.iff_sub,LogC.instRaise]
  exact congrArg₂ L.iff (R.reader_beta b T a x) (R.reader_beta b T c x)
namespace Form
variable {P:Specification S} {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J N H:Set S} {R:ChanC S}
    (h:R.Form L I J N H) {T a c:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
include h hT mT
lemma futureRead (b:Bool) (ha:Ty P Γ a (R.side b T)) (ma:Moded γ a .data)
    (e:Emb P Γ γ Δ δ) {x} (hx:Ty P Δ x ((R.side (!b) T).rename e.idx)) (mx:Moded δ x .data):
    (L.rename e).Fml ((R.rename e.idx).readAt b (T.rename e.idx) (a.rename e.idx) x):=by
  have ht:=fun s hs => e.typing (hT s hs)
  have at':=e.typing ha
  cases b <;> simp only [side,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
    logTy_ren,predTy_ren] at at' hx
  . exact (h.rename e).eval_formula ht (e.moded mT) hx mx at' (e.moded ma)
  . exact (h.rename e).eval_formula ht (e.moded mT) at' (e.moded ma) hx mx
section
variable (b) (ha:Ty P Γ a (R.side b T)) (ma:Moded γ a .data)
    (hc:Ty P Γ c (R.side b T)) (mc:Moded γ c .data)
include ha ma hc mc
lemma futureTest
    (e:Emb P Γ γ Δ δ) {x} (hx:Ty P Δ x ((R.side (!b) T).rename e.idx)) (mx:Moded δ x .data):
    (L.rename e).Fml (((R.agree b L.code T a c).rename (Tm.liftRen e.idx)).instantiate x) /\
    (Prov P Δ δ (((R.agree b L.code T a c).rename (Tm.liftRen e.idx)).instantiate x) ↔
    EquivF P Δ δ ((R.rename e.idx).readAt b (T.rename e.idx) (a.rename e.idx) x)
      ((R.rename e.idx).readAt b (T.rename e.idx) (c.rename e.idx) x)):=by
  rw [agree_ren,agree_beta,← Setup.code_ren]
  have f:=h.futureRead hT mT b ha ma e hx mx
  have g:=h.futureRead hT mT b hc mc e hx mx
  exact ⟨(L.rename e).iff_formula f g,(L.rename e).equivalent_of_iff f g,(L.rename e).iff_of_equivalent f g⟩
lemma agreement:
    L.Family (R.side (!b) T) (R.agree b L.code T a c):=
  fun _ _ e _ hx mx => (h.futureTest hT mT b ha ma hc mc e hx mx).1
end
end Form
end ChanC
end
universe u
variable {S:Type u} {P:Specification S}
namespace Setup
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) {A B:Tm S}
abbrev Sections (P:Specification S) (Γ:Ctx S) (γ:Modes) (T Q:Tm S):=
  ∀ Δ δ (e:Emb P Γ γ Δ δ) a,Ty P Δ a (T.rename e.idx) ->
    Moded δ a .data -> Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a)
lemma piRule {I:Set S} (R:L.Route I)
    {T Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family T Q):
    L.Fml (all R T Q) /\ (Prov P Γ γ (all R T Q) ↔ Sections P Γ γ T Q):=by
  obtain ⟨s,hs⟩:=R.triple.domain.1
  exact binderRule R hT mT (hT s hs) (hQ.opened (hT s hs))
lemma sectionRule {I} (K:L.Route I)
    {T Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family T Q)
    {F:∀ Δ δ,Emb P Γ γ Δ δ -> Tm S -> Prop}
    (read:∀ Δ δ (e:Emb P Γ γ Δ δ) a,Ty P Δ a (T.rename e.idx) -> Moded δ a .data ->
      (Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a) ↔ F Δ δ e a)):
    Prov P Γ γ (all K T Q) ↔ ∀ Δ δ (e:Emb P Γ γ Δ δ) a,
      Ty P Δ a (T.rename e.idx) -> Moded δ a .data -> F Δ δ e a:=by
  refine (L.piRule K hT mT hQ).2.trans ⟨fun h Δ δ e a t m => (read Δ δ e a t m).1 (h Δ δ e a t m),
    fun h Δ δ e a t m => (read Δ δ e a t m).2 (h Δ δ e a t m)⟩
lemma all_formula_family {I:Set S} (R:L.Route I)
    {T Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    {s:S} (hs:Ty P Γ T (.sort s)) (hQ:L.Family T Q):
    L.Fml (all R T Q):=(binderRule R hT mT hs (hQ.opened hs)).1
lemma all_intro_future {I:Set S} (R:L.Route I)
    {T Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    {s:S} (hs:Ty P Γ T (.sort s)) (hQ:L.Family T Q)
    (h:∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ)
      (a:Tm S),Ty P Δ a (T.rename e.idx) -> Moded δ a .data ->
      Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a)):
    Prov P Γ γ (all R T Q):=
  (binderRule R hT mT hs (hQ.opened hs)).2.mpr h
lemma all_elim_family {I:Set S} (R:L.Route I)
    {T Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    {s:S} (hs:Ty P Γ T (.sort s)) (hQ:L.Family T Q)
    {a:Tm S} (ha:Ty P Γ a T) (ma:Moded γ a .data)
    (hp:Prov P Γ γ (all R T Q)):Prov P Γ γ (Q.instantiate a):=by
  let e:=Emb.refl hs.valid γ
  have he:Tm.liftRen id = id:=by funext n; cases n <;> rfl
  have ev:=(binderRule R hT mT hs (hQ.opened hs)).2.mp hp Γ γ e a
  simpa only [e,Emb.refl,he,Tm.ren_id] using ev (by simpa [e,Emb.refl] using ha) ma
end Setup
structure QuantC (S:Type u) where
  into:PWrap S
  out:PWrap S
instance:CodeAction S (QuantC S) where
  act c x:=⟨CodeAction.act c x.into,CodeAction.act c x.out⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace QuantC
variable (K:QuantC S)
def rename (ρ:Nat -> Nat):QuantC S:=⟨K.into.rename ρ,K.out.rename ρ⟩
def subst (σ:SubEnv S):QuantC S:=⟨K.into.subst σ,K.out.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    K.subst (Tm.var ∘ ρ) = K.rename ρ:=CodeAction.varRen K ρ rfl
def all (T Q:Tm S):=K.out.apply (.pi .dp T ((K.into.rename Nat.succ).apply Q))
lemma ren_comp (ρ τ:Nat -> Nat):(K.rename τ).rename ρ = K.rename (ρ ∘ τ):=
  CodeAction.fuse (Fusion.rr ρ τ) K
lemma instRaise (a:Tm S):(K.rename Nat.succ).subst (Tm.single a) = K:=
  CodeAction.fuse (Fusion.cancel a) K
lemma all_sub (T Q:Tm S) (σ:SubEnv S):
    (K.all T Q).subst σ = (K.subst σ).all (T.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [all,subst,PWrap.apply_sub,Tm.subst,PWrap.sub_ren,PWrap.ren_sub]
  rfl
abbrev all_ren (T Q:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(K.all_sub T Q (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
end QuantC
namespace QRoute
variable {Γ Δ:Ctx S} {γ δ:Modes} {W:Witnesses P Γ γ}
    {C:ProfileSet S} {b I:Set S}
def code (R:QRoute W C b I):QuantC S:=⟨R.inCode,R.outCode⟩
lemma code_ren (R:QRoute W C b I) (e:Emb P Γ γ Δ δ):
    (R.rename e).code = R.code.rename e.idx:=rfl
end QRoute
end S_wpc_barendregt_geuvers_klop.Labelled
namespace S_wpc_barendregt_geuvers_klop.Labelled.Setup
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
    {C:ProfileSet S} (L:Setup P Γ γ C)
lemma code_iff (A B:Tm S):L.code.iff A B = L.iff A B:=rfl
end S_wpc_barendregt_geuvers_klop.Labelled.Setup
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u
variable {S:Type u} {P:Specification S}
namespace Tm
lemma lifted_comp (ρ τ:Nat -> Nat):liftRen ρ ∘ liftRen τ = liftRen (ρ ∘ τ):=by
  funext n; cases n <;> rfl
lemma callback_ren (Q a:Tm S) (ρ τ:Nat -> Nat):
    ((Q.rename (liftRen ρ)).instantiate a).rename τ =
      (Q.rename (liftRen (τ ∘ ρ))).instantiate (a.rename τ):=by
  rw [← instRen,ren_comp,lifted_comp]
end Tm
namespace LogC
variable (L:LogC S)
def guardBody (G Q:Tm S):=(L.rename Nat.succ).imp G Q
def guardAll (K:QuantC S) (T G Q:Tm S):=K.all T (L.guardBody G Q)
lemma guardBody_ren (G Q:Tm S) (ρ:Nat -> Nat):
    (L.guardBody G Q).rename (Tm.liftRen ρ) =
      (L.rename ρ).guardBody (G.rename (Tm.liftRen ρ)) (Q.rename (Tm.liftRen ρ)):=by
  simp only [guardBody,imp_ren,ren_comp]
  rfl
lemma guardBody_instantiate (G Q a:Tm S):
    (L.guardBody G Q).instantiate a = L.imp (G.instantiate a) (Q.instantiate a):=by
  simp only [guardBody,Tm.instantiate,imp_sub,instRaise]
lemma guardAll_ren (K:QuantC S) (T G Q:Tm S) (ρ:Nat -> Nat):
    (L.guardAll K T G Q).rename ρ =
      (L.rename ρ).guardAll (K.rename ρ) (T.rename ρ)
        (G.rename (Tm.liftRen ρ)) (Q.rename (Tm.liftRen ρ)):=by
  simp only [guardAll,QuantC.all_ren,guardBody_ren]
end LogC
namespace Setup
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) {I:Set S} (K:L.Route I)
    {T G Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (hG:L.Family T G) (hQ:L.Family T Q)
lemma allAt {I:Set S} (K:L.Route I)
    {T Q:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family T Q)
    (e:Emb P Γ γ Δ δ):
    Prov P Δ δ ((K.code.all T Q).rename e.idx) ↔
      ∀ Θ θ (f:Emb P Δ δ Θ θ) a,Ty P Θ a (T.rename (f.idx ∘ e.idx)) ->
        Moded θ a .data -> Prov P Θ θ ((Q.rename (Tm.liftRen (f.idx ∘ e.idx))).instantiate a):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  rw [QuantC.all_ren,← QRoute.code_ren]
  change Prov P Δ δ (all (L:=L.rename e) (K.rename e) _ _) ↔ _
  simpa only [Tm.ren_comp,Tm.lifted_comp] using
    (binderRule (K.rename e) (fun r hr => e.typing (hT r hr)) (e.moded mT)
      (e.typing (hT s hs)) ((hQ.rename e).opened (e.typing (hT s hs)))).2
include hT mT hG hQ
 lemma guardAll_formula:L.Fml (L.code.guardAll K.code T G Q):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  exact L.all_formula_family K hT mT (hT s hs) (hG.code_imp hQ)
 lemma guardFuture {Δ δ} (e:Emb P Γ γ Δ δ) {a:Tm S}
    (ha:Ty P Δ a (T.rename e.idx)) (ma:Moded δ a .data)
    (hp:Prov P Γ γ (L.code.guardAll K.code T G Q)):
    Prov P Δ δ ((G.rename (Tm.liftRen e.idx)).instantiate a) ->
    Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  have ev:=(binderRule K hT mT (hT s hs) ((hG.code_imp hQ).opened (hT s hs))).2.1 hp Δ δ e a ha ma
  change Prov P Δ δ (((L.code.guardBody G Q).rename _).instantiate a) at ev
  rw [LogC.guardBody_ren,LogC.guardBody_instantiate] at ev
  exact (L.rename e).imp_elim (hG _ _ e a ha ma) (hQ _ _ e a ha ma) ev
 lemma guardAll_intro
    (h:∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ),
      ∀ a,Ty P Δ a (T.rename e.idx) -> Moded δ a .data ->
      Prov P Δ δ ((G.rename (Tm.liftRen e.idx)).instantiate a) ->
      Prov P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a)):
    Prov P Γ γ (L.code.guardAll K.code T G Q):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  apply L.all_intro_future K hT mT (hT s hs) (hG.code_imp hQ)
  intro Δ δ e a ha ma
  have hg:=hG _ _ e a ha ma
  have hq:=hQ _ _ e a ha ma
  change Prov P Δ δ (((L.code.guardBody G Q).rename (Tm.liftRen e.idx)).instantiate a)
  rw [LogC.guardBody_ren,LogC.guardBody_instantiate]
  apply (L.rename e).imp_intro_future hg hq
  intro Θ θ f hh
  have hh':Prov P Θ θ ((G.rename (Tm.liftRen (f.idx ∘ e.idx))).instantiate (a.rename f.idx)):=by
    simpa only [Tm.callback_ren] using hh
  have ht:Ty P Θ (a.rename f.idx) (T.rename (f.idx ∘ e.idx)):=by
    simpa only [Tm.ren_comp] using f.typing ha
  simpa only [Tm.callback_ren,Emb.comp] using h Θ θ (e.comp f) _ ht (f.moded ma) hh'
end Setup
end S_wpc_barendregt_geuvers_klop.Labelled
namespace S_wpc_barendregt_geuvers_klop.Labelled.Setup
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} (L:Setup P Γ γ C) {A B D E F:Tm S}
lemma cond_yes (hA:L.Fml A) (hB:L.Fml B) (hD:L.Fml D)
    (hE:L.Fml E) (he:EquivF P Γ γ E (L.code.cond A B D))
    (ha:Prov P Γ γ A):EquivF P Γ γ E B:=by
  apply L.equivalent_of_iff hE hB
  refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.cond (.atom 1) (.atom 2) (.atom 3)),.fact (.atom 1)] (.iff (.atom 0) (.atom 2)) rfl ⟨he,ha,trivial⟩ <;> assumption
lemma cond_no (hA:L.Fml A) (hB:L.Fml B) (hD:L.Fml D)
    (hE:L.Fml E) (he:EquivF P Γ γ E (L.code.cond A B D))
    (ha:Prov P Γ γ (L.neg A)):EquivF P Γ γ E D:=by
  apply L.equivalent_of_iff hE hD
  refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.cond (.atom 1) (.atom 2) (.atom 3)),.fact (.neg (.atom 1))] (.iff (.atom 0) (.atom 3)) rfl ⟨he,ha,trivial⟩ <;> assumption
end S_wpc_barendregt_geuvers_klop.Labelled.Setup
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u
variable {S:Type u} {P:Specification S}
namespace ChanC
variable (R:ChanC S)
def relation (L:LogC S) (K:QuantC S) (T G y z:Tm S):=
  L.guardAll K (R.predTy T) G (R.agree false L T y z)
lemma relation_ren (L:LogC S) (K:QuantC S) (T G y z:Tm S) (ρ:Nat -> Nat):
    (R.relation L K T G y z).rename ρ =
      (R.rename ρ).relation (L.rename ρ) (K.rename ρ) (T.rename ρ)
        (G.rename (Tm.liftRen ρ)) (y.rename ρ) (z.rename ρ):=by
  simp only [relation,LogC.guardAll_ren,predTy_ren,agree_ren]
def FutureTests (P:Specification S) (Γ:Ctx S) (γ:Modes) (T G y z:Tm S):Prop:=
    ∀ (Δ:Ctx S) (δ:Modes) (e:Emb P Γ γ Δ δ),
      ∀ p,Ty P Δ p ((R.rename e.idx).predTy (T.rename e.idx)) -> Moded δ p .data ->
      Prov P Δ δ ((G.rename (Tm.liftRen e.idx)).instantiate p) ->
      EquivF P Δ δ ((R.rename e.idx).eval (T.rename e.idx) p (y.rename e.idx))
        ((R.rename e.idx).eval (T.rename e.idx) p (z.rename e.idx))
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J H N:Set S} {R:ChanC S}
    (h:R.Form L I J N H) {T y z:Tm S}
include h
variable (K:L.Route H)
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    {G p:Tm S} (hG:L.Family (R.predTy T) G)
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data)
    (hz:Ty P Γ z (R.logTy T)) (mz:Moded γ z .data)
include hT mT hG hy my hz mz
lemma relation_formula:
    L.Fml (R.relation L.code K.code T G y z):=
  L.guardAll_formula K (h.predicate_sorted hT) (h.predicate_mode mT) hG
    (h.agreement hT mT false hy my hz mz)
lemma relation_tests:Prov P Γ γ (R.relation L.code K.code T G y z) ↔
    R.FutureTests P Γ γ T G y z:=by
  constructor
  . intro he Δ δ e p hp mp hg
    have hp':Ty P Δ p ((R.predTy T).rename e.idx):=by
      simpa only [predTy_ren] using hp
    apply (h.futureTest hT mT false hy my hz mz e hp' mp).2.1
    exact L.guardFuture K (h.predicate_sorted hT) (h.predicate_mode mT) hG
      (h.agreement hT mT false hy my hz mz) e hp' mp he hg
  . intro hh
    apply L.guardAll_intro K (h.predicate_sorted hT) (h.predicate_mode mT) hG
      (h.agreement hT mT false hy my hz mz)
    intro Δ δ e p hp mp hg
    apply (h.futureTest hT mT false hy my hz mz e hp mp).2.2
    exact hh Δ δ e p (by simpa only [predTy_ren] using hp) mp hg
lemma relation_intro
    (hh:R.FutureTests P Γ γ T G y z):
    Prov P Γ γ (R.relation L.code K.code T G y z):=
  (h.relation_tests K hT mT hG hy my hz mz).2 hh
lemma relation_elim
    (hp:Ty P Γ p (R.predTy T)) (mp:Moded γ p .data)
    (he:Prov P Γ γ (R.relation L.code K.code T G y z))
    (hg:Prov P Γ γ (G.instantiate p)):
    EquivF P Γ γ (R.eval T p y) (R.eval T p z):=by
  let e:=Emb.refl hp.valid γ
  have hr:R.rename id = R:=by cases R; simp [ChanC.rename,DWrap.ren_id]
  have liftId:Tm.liftRen id = id:=by funext n; cases n <;> rfl
  have test:=(h.relation_tests K hT mT hG hy my hz mz).1 he Γ γ e p
  simpa only [e,Emb.refl,hr,Tm.ren_id,liftId] using
    test (by simpa only [e,Emb.refl,hr,Tm.ren_id] using hp) mp
      (by simpa only [e,Emb.refl,liftId,Tm.ren_id] using hg)
end Form
end ChanC
namespace Setup
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {A B D:Tm S}
lemma Fml.equivalent_refl (hA:L.Fml A):EquivF P Γ γ A A:=by
  obtain ⟨s,hs⟩:=hA.sorted L
  exact .refl hs
lemma Fml.equivalent_trans (_:L.Fml A) (_:L.Fml B) (_:L.Fml D)
    (hab:EquivF P Γ γ A B) (hbd:EquivF P Γ γ B D):EquivF P Γ γ A D:=hab.trans hbd
end Setup
structure CopyC (S:Type u) where
  source:DWrap S true
  first:DWrap S true
  inner:PairC S
  outer:PairC S
instance:CodeAction S (CopyC S) where
  act c x:=⟨CodeAction.act c x.source,CodeAction.act c x.first,CodeAction.act c x.inner,CodeAction.act c x.outer⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace CopyC
variable (R:CopyC S)
def rename (ρ:Nat -> Nat):CopyC S:=
  ⟨R.source.rename ρ,R.first.rename ρ,R.inner.rename ρ,R.outer.rename ρ⟩
def subst (σ:SubEnv S):CopyC S:=
  ⟨R.source.subst σ,R.first.subst σ,R.inner.subst σ,R.outer.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    R.subst (Tm.var ∘ ρ) = R.rename ρ:=CodeAction.varRen R ρ rfl
def firstType (T:Tm S):=R.first.apply T
def middleType (T:Tm S):=R.inner.car (R.firstType T)
def car (T:Tm S):=R.outer.car (R.middleType T)
def bitInner (L:LogC S) (T y:Tm S):=
  R.outer.recover L (R.middleType T) y (R.inner.bitBody L (R.firstType T))
def bitOuter (L:LogC S) (T y:Tm S):=R.outer.bit L (R.middleType T) y
def observe (L:LogC S) (T y a:Tm S):=
  R.outer.recover L (R.middleType T) y
    (R.inner.recBody L (R.firstType T) (R.first.contraCallback T a))
def tagged (L:LogC S) (t:Fin 3) (T x:Tm S):=
  R.outer.emb L (t == 2) (R.middleType T)
    (R.inner.emb L (t == 1) (R.firstType T) (DWrap.reencode R.source R.first T x))
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
structure Form (L:Setup P Γ γ C) (I X J₁ J₂ J₃ J₄ J₅:Set S):Prop where
  source:R.source.Form L I X
  first:R.first.Form L I J₁
  inner:R.inner.Form L J₁ J₂ J₃
  outer:R.outer.Form L J₃ J₄ J₅
namespace Form
variable {R:CopyC S} {L:Setup P Γ γ C} {I X J₁ J₂ J₃ J₄ J₅:Set S}
    (h:R.Form L I X J₁ J₂ J₃ J₄ J₅)
include h
variable {T y a x:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
include hT mT
lemma tagged_typed (t:Fin 3) (hx:Ty P Γ x (R.source.apply T)) (mx:Moded γ x .data):
    Ty P Γ (R.tagged L.code t T x) (R.car T) /\ Moded γ (R.tagged L.code t T x) .data:=by
  have hy:=h.source.reencode_typed h.first hT mT hx mx
  have hz:=h.inner.emb_typed (h.first.sorted hT) (h.first.mode mT) (t == 1) hy.1 hy.2
  exact h.outer.emb_typed (h.inner.sorted (h.first.sorted hT)) (h.inner.mode (h.first.mode mT)) (t == 2) hz.1 hz.2
lemma bitOuter_formula (hy:Ty P Γ y (R.car T)) (my:Moded γ y .data):
    L.Fml (R.bitOuter L.code T y):=
  h.outer.bit_formula (h.inner.sorted (h.first.sorted hT)) (h.inner.mode (h.first.mode mT)) hy my
lemma bitInner_formula (hy:Ty P Γ y (R.car T)) (my:Moded γ y .data):
    L.Fml (R.bitInner L.code T y):=
  h.outer.rec_formula (h.inner.sorted (h.first.sorted hT)) (h.inner.mode (h.first.mode mT)) hy my
    (h.inner.bitBody_family (h.first.sorted hT) (h.first.mode mT))
lemma observe_formula (hy:Ty P Γ y (R.car T)) (my:Moded γ y .data)
    (ha:Ty P Γ a T) (ma:Moded γ a .data):L.Fml (R.observe L.code T y a):=
  h.outer.rec_formula (h.inner.sorted (h.first.sorted hT)) (h.inner.mode (h.first.mode mT)) hy my
    (h.inner.recBody_family (h.first.sorted hT) (h.first.mode mT)
      (h.first.contraCallback_family hT mT ha ma))
variable (t:Fin 3) (hx:Ty P Γ x (R.source.apply T)) (mx:Moded γ x .data)
include hx mx
lemma tagged_read:
    let y:=R.tagged L.code t T x
    Prov P Γ γ (L.code.sign (t == 2) (R.bitOuter L.code T y)) /\
    Prov P Γ γ (L.code.sign (t == 1) (R.bitInner L.code T y)) /\
    ∀ {a},Ty P Γ a T -> Moded γ a .data ->
      EquivF P Γ γ (R.observe L.code T y a) (R.source.observe T x a):=by
  have s:=h.first.sorted hT
  have m:=h.first.mode mT
  have src:=Spine.abstract h.first hT mT (h.source.evalCallback_family hT mT hx mx)
  have hy:=src.1
  have hz:=h.inner.emb_typed s m (t == 1) hy.1 hy.2
  have so:=h.inner.sorted s
  have mo:=h.inner.mode m
  have read:=fun {Q:Tm S} (q:L.Family _ Q) => h.outer.recoveryStep so mo (t == 2) hz.1 hz.2 q
  refine ⟨h.outer.emb_bit so mo (t == 2) hz.1 hz.2,?_,?_⟩
  . have e:=read (h.inner.bitBody_family s m)
    rw [PairC.bitBody_instantiate] at e
    exact (e.sign _).cut.2.prove (h.inner.emb_bit s m _ hy.1 hy.2)
  . intro a ha ma
    have q:=h.first.contraCallback_family hT mT ha ma
    have e:=read (h.inner.recBody_family s m q)
    rw [PairC.recBody_instantiate] at e
    have f:=h.inner.recoveryStep s m (t == 1) hy.1 hy.2 q
    rw [DWrap.contraCallback_instantiate] at f
    have last:=src.2 ⟨ha,ma⟩
    rw [DWrap.evalCallback_instantiate] at last
    exact ((e.trans f).trans last).cut
lemma tagged_bitOuter:
    Prov P Γ γ (L.code.sign (t == 2) (R.bitOuter L.code T (R.tagged L.code t T x))):=
  (h.tagged_read hT mT t hx mx).1
lemma tagged_bitInner:
    Prov P Γ γ (L.code.sign (t == 1) (R.bitInner L.code T (R.tagged L.code t T x))):=
  (h.tagged_read hT mT t hx mx).2.1
lemma tagged_observe (ha:Ty P Γ a T) (ma:Moded γ a .data):
    EquivF P Γ γ (R.observe L.code T (R.tagged L.code t T x) a) (R.source.observe T x a):=
  (h.tagged_read hT mT t hx mx).2.2 ha ma
end Form
end CopyC
namespace Setup.Fml
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {A B:Tm S}
lemma equivalent_of_future (hA:L.Fml A) (hB:L.Fml B)
    (hab:∀ Δ δ (e:Emb P Γ γ Δ δ),
      Prov P Δ δ (A.rename e.idx) -> Prov P Δ δ (B.rename e.idx))
    (hba:∀ Δ δ (e:Emb P Γ γ Δ δ),
      Prov P Δ δ (B.rename e.idx) -> Prov P Δ δ (A.rename e.idx)):EquivF P Γ γ A B:=by
  obtain ⟨s,hs⟩:=hA.sorted L
  obtain ⟨t,ht⟩:=hB.sorted L
  exact ⟨hab _ _ (Emb.cons hs .proof) (Prov.of_var hs),
    hba _ _ (Emb.cons ht .proof) (Prov.of_var ht)⟩
end Setup.Fml
namespace Tm
lemma liftSub_single_liftRen_succ (a:Tm S):
    liftSub (single a) ∘ liftRen Nat.succ = var:=by
  funext n; cases n <;> rfl
end Tm
namespace LogC
variable (L:LogC S)
lemma guardBody_sub (G Q:Tm S) (σ:SubEnv S):
    (L.guardBody G Q).subst (Tm.liftSub σ) =
      (L.subst σ).guardBody (G.subst (Tm.liftSub σ)) (Q.subst (Tm.liftSub σ)):=by
  simp only [guardBody,imp_sub,subst,rename,PWrap.sub_ren,PWrap.ren_sub,
    Tm.sub_ren,Tm.ren_sub]
  rfl
lemma guardAll_sub (K:QuantC S) (T G Q:Tm S) (σ:SubEnv S):
    (L.guardAll K T G Q).subst σ =
      (L.subst σ).guardAll (K.subst σ) (T.subst σ)
        (G.subst (Tm.liftSub σ)) (Q.subst (Tm.liftSub σ)):=by
  simp only [guardAll,QuantC.all_sub,guardBody_sub]
end LogC
namespace ChanC
variable (R:ChanC S)
lemma relation_sub (L:LogC S) (K:QuantC S) (T G y z:Tm S) (σ:SubEnv S):
    (R.relation L K T G y z).subst σ =
      (R.subst σ).relation (L.subst σ) (K.subst σ) (T.subst σ)
        (G.subst (Tm.liftSub σ)) (y.subst σ) (z.subst σ):=by
  simp only [relation,LogC.guardAll_sub,predTy_sub,agree_sub]
def classBody (L:LogC S) (K:QuantC S) (T G y:Tm S):=
  (R.rename Nat.succ).relation (L.rename Nat.succ) (K.rename Nat.succ) (T.rename Nat.succ)
    (G.rename (Tm.liftRen Nat.succ)) (.var 0) (y.rename Nat.succ)
def classPred (L:LogC S) (K:QuantC S) (T G y:Tm S):=
  R.pred T (R.classBody L K T G y)
lemma classBody_ren (L:LogC S) (K:QuantC S) (T G y:Tm S) (ρ:Nat -> Nat):
    (R.classBody L K T G y).rename (Tm.liftRen ρ) =
      (R.rename ρ).classBody (L.rename ρ) (K.rename ρ) (T.rename ρ)
        (G.rename (Tm.liftRen ρ)) (y.rename ρ):=by
  simp only [classBody,relation_ren,ren_comp,LogC.ren_comp,QuantC.ren_comp,
    Tm.ren_comp,Tm.lifted_comp,Tm.rename,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen]
  rfl
lemma classBody_instantiate (L:LogC S) (K:QuantC S) (T G y w:Tm S):
    (R.classBody L K T G y).instantiate w = R.relation L K T G w y:=by
  simp only [classBody,Tm.instantiate,relation_sub,instRaise,LogC.instRaise,
    QuantC.instRaise,Tm.sub_ren,
    Tm.liftSub_single_liftRen_succ,Tm.subst,Tm.single,
    show Tm.single w ∘ Nat.succ = (Tm.var:SubEnv S) from rfl,Tm.sub_var]
namespace Form
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J H N:Set S} {R:ChanC S}
    (h:R.Form L I J N H) (K:L.Route H)
    {T G Q y z w:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
include h hT mT
 lemma classBody_family (hG:L.Family (R.predTy T) G)
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data):
    L.Family (R.logTy T) (R.classBody L.code K.code T G y):=by
  intro Δ δ e w hw mw
  rw [classBody_ren,classBody_instantiate]
  have hg:(L.rename e).Family ((R.rename e.idx).predTy (T.rename e.idx))
      (G.rename (Tm.liftRen e.idx)):=by simpa only [predTy_ren] using hG.rename e
  exact (h.rename e).relation_formula (K.rename e) (fun s hs => e.typing (hT s hs)) (e.moded mT) hg
    (by simpa only [logTy_ren] using hw) mw
    (by simpa only [logTy_ren] using e.typing hy) (e.moded my)
 lemma classPred_typed (hG:L.Family (R.predTy T) G)
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data)
    {s:S} (hs:Ty P Γ (R.rawType T) (.sort s)):
    Ty P Γ (R.classPred L.code K.code T G y) (R.predTy T) /\
      Moded γ (R.classPred L.code K.code T G y) .data:=
  h.pred_typed hT mT (h.classBody_family K hT mT hG hy my) hs
end Form
end ChanC
namespace LogC
variable (L:LogC S)
def negBody (Q:Tm S):=(L.rename Nat.succ).neg Q
def ex (K:QuantC S) (T Q:Tm S):=L.neg (K.all T (L.negBody Q))
lemma negBody_ren (Q:Tm S) (ρ:Nat -> Nat):
    (L.negBody Q).rename (Tm.liftRen ρ) = (L.rename ρ).negBody (Q.rename (Tm.liftRen ρ)):=by
  simp only [negBody,neg_ren,ren_comp]
  rfl
lemma negBody_instantiate (Q a:Tm S):(L.negBody Q).instantiate a = L.neg (Q.instantiate a):=by
  simp only [negBody,Tm.instantiate,neg_sub,instRaise]
lemma negBody_sub (Q:Tm S) (σ:SubEnv S):
    (L.negBody Q).subst (Tm.liftSub σ) = (L.subst σ).negBody (Q.subst (Tm.liftSub σ)):=by
  simp only [negBody,neg_sub,subst,rename,PWrap.sub_ren,PWrap.ren_sub,
    Tm.sub_ren,Tm.ren_sub]
  rfl
lemma ex_sub (K:QuantC S) (T Q:Tm S) (σ:SubEnv S):
    (L.ex K T Q).subst σ = (L.subst σ).ex (K.subst σ) (T.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [ex,neg_sub,QuantC.all_sub,negBody_sub]
end LogC
namespace Setup
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) {I:Set S} (K:L.Route I)
    {T Q B:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data) (hQ:L.Family T Q)
include hT mT hQ
lemma ex_formula:L.Fml (L.code.ex K.code T Q):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  exact L.neg_formula (L.all_formula_family K hT mT (hT s hs) hQ.code_neg)
end
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) {I:Set S} (K:L.Route I)
    {T Q R:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
    (hQ:L.Family T Q) (hR:L.Family T R)
include hT mT hQ hR
lemma all_equivalent_future
    (hh:∀ Δ δ (e:Emb P Γ γ Δ δ) a,
      Ty P Δ a (T.rename e.idx) -> Moded δ a .data ->
      EquivF P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a)
        ((R.rename (Tm.liftRen e.idx)).instantiate a)):
    EquivF P Γ γ (K.code.all T Q) (K.code.all T R):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  apply (L.all_formula_family K hT mT (hT s hs) hQ).equivalent_of_future
    (L.all_formula_family K hT mT (hT s hs) hR)
  . intro Δ δ e hp
    apply (L.allAt K hT mT hR e).2
    intro Θ θ f a ha ma
    exact (hh Θ θ (e.comp f) a ha ma).1.prove ((L.allAt K hT mT hQ e).1 hp Θ θ f a ha ma)
  . intro Δ δ e hp
    apply (L.allAt K hT mT hQ e).2
    intro Θ θ f a ha ma
    exact (hh Θ θ (e.comp f) a ha ma).2.prove ((L.allAt K hT mT hR e).1 hp Θ θ f a ha ma)
lemma ex_equivalent_future
    (hh:∀ Δ δ (e:Emb P Γ γ Δ δ) a,
      Ty P Δ a (T.rename e.idx) -> Moded δ a .data ->
      EquivF P Δ δ ((Q.rename (Tm.liftRen e.idx)).instantiate a)
        ((R.rename (Tm.liftRen e.idx)).instantiate a)):
    EquivF P Γ γ (L.code.ex K.code T Q) (L.code.ex K.code T R):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  have he:=L.all_equivalent_future K hT mT hQ.code_neg hR.code_neg (by
    intro Δ δ e a ha ma
    change EquivF P Δ δ (((L.code.negBody Q).rename (Tm.liftRen e.idx)).instantiate a)
      (((L.code.negBody R).rename (Tm.liftRen e.idx)).instantiate a)
    simp only [LogC.negBody_ren,LogC.negBody_instantiate]
    exact (L.rename e).neg_equivalent (hQ _ _ e a ha ma) (hR _ _ e a ha ma) (hh _ _ e a ha ma))
  exact L.neg_equivalent (L.all_formula_family K hT mT (hT s hs) hQ.code_neg)
    (L.all_formula_family K hT mT (hT s hs) hR.code_neg) he
end Setup
namespace ChanC
variable (R:ChanC S)
lemma pred_ren (T Q:Tm S) (ρ:Nat -> Nat):
    (R.pred T Q).rename ρ = (R.rename ρ).pred (T.rename ρ) (Q.rename (Tm.liftRen ρ)):=by
  simp only [pred,DWrap.build_ren,rawType_ren,Tm.compose_ren,
    DWrap.reencodeBody_ren,DWrap.argRen,ite_true,rename]
def predCmp (L:LogC S) (K:QuantC S) (T p q:Tm S):=
  K.all (R.logTy T) (R.agree true L T p q)
lemma predCmp_sub (L:LogC S) (K:QuantC S) (T p q:Tm S) (σ:SubEnv S):
    (R.predCmp L K T p q).subst σ =
      (R.subst σ).predCmp (L.subst σ) (K.subst σ) (T.subst σ) (p.subst σ) (q.subst σ):=by
  simp only [predCmp,QuantC.all_sub,logTy_sub,agree_sub]
abbrev predCmp_ren (L:LogC S) (K:QuantC S) (T p q:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.predCmp_sub L K T p q (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
namespace Form
variable {Γ Δ:Ctx S} {γ δ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J H N:Set S} {R:ChanC S}
    (h:R.Form L I J N H) {T p q y:Tm S}
    (hT:SortAt P Γ T I) (mT:Moded γ T .data)
include h hT mT
variable (K:L.Route J)
    (hp:Ty P Γ p (R.predTy T)) (mp:Moded γ p .data)
    (hq:Ty P Γ q (R.predTy T)) (mq:Moded γ q .data)
include hp mp hq mq
lemma predCmp_formula:
    L.Fml (R.predCmp L.code K.code T p q):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  exact L.all_formula_family K (h.logical_sorted hT) (h.logical_mode mT) (h.logical_sorted hT s hs)
    (h.agreement hT mT true hp mp hq mq)
lemma predCmp_elim
    (hy:Ty P Γ y (R.logTy T)) (my:Moded γ y .data)
    (he:Prov P Γ γ (R.predCmp L.code K.code T p q)):
    EquivF P Γ γ (R.eval T p y) (R.eval T q y):=by
  obtain ⟨s,hs⟩:=K.triple.domain.1
  have he':=L.all_elim_family K (h.logical_sorted hT) (h.logical_mode mT) (h.logical_sorted hT s hs)
    (h.agreement hT mT true hp mp hq mq) hy my he
  rw [agree_beta,Setup.code_iff] at he'
  exact L.equivalent_of_iff (h.eval_formula hT mT hp mp hy my) (h.eval_formula hT mT hq mq hy my) he'
lemma predCmp_intro
    (hh:∀ Δ δ (e:Emb P Γ γ Δ δ) y,
      Ty P Δ y ((R.rename e.idx).logTy (T.rename e.idx)) -> Moded δ y .data ->
      EquivF P Δ δ ((R.rename e.idx).eval (T.rename e.idx) (p.rename e.idx) y)
        ((R.rename e.idx).eval (T.rename e.idx) (q.rename e.idx) y)):
    Prov P Γ γ (R.predCmp L.code K.code T p q):=by
  exact (L.sectionRule K (h.logical_sorted hT) (h.logical_mode mT) (h.agreement hT mT true hp mp hq mq)
    (fun _ _ e _ ht mt => (h.futureTest hT mT true hp mp hq mq e ht mt).2)).2
    fun Δ δ e y t m => hh Δ δ e y (by simpa only [logTy_ren] using t) m
end Form
end ChanC
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u} {P:Specification S}
namespace DWrap
lemma reencodeBody_sub (R R':DWrap S true) (T:Tm S) (σ:SubEnv S):
    (reencodeBody R R' T).subst (Tm.liftSub σ) =
      reencodeBody (R.subst σ) (R'.subst σ) (T.subst σ):=by
  simp only [reencodeBody,reencode_sub,sub_ren,ren_sub,
    Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub]
  rfl
end DWrap
namespace Tm
lemma liftSub_succ_natural (σ:SubEnv S):
    liftSub (liftSub σ) ∘ liftRen Nat.succ =
      (fun n => (liftSub σ n).rename (liftRen Nat.succ)):=by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp_apply,liftSub,liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,ren_comp]
    rfl
end Tm
namespace ChanC
variable (R:ChanC S)
lemma pred_sub (T Q:Tm S) (σ:SubEnv S):
    (R.pred T Q).subst σ = (R.subst σ).pred (T.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [pred,DWrap.build_sub,DWrap.argSub,ite_true,
    Tm.compose_sub,DWrap.reencodeBody_sub,rawType_sub,subst]
lemma classBody_sub (L:LogC S) (K:QuantC S) (T G y:Tm S) (σ:SubEnv S):
    (R.classBody L K T G y).subst (Tm.liftSub σ) =
      (R.subst σ).classBody (L.subst σ) (K.subst σ) (T.subst σ)
        (G.subst (Tm.liftSub σ)) (y.subst σ):=by
  simp only [classBody,relation_sub,subst,rename,DWrap.sub_ren,DWrap.ren_sub,
    LogC.sub_ren,LogC.ren_sub,QuantC.subst,QuantC.rename,
    PWrap.sub_ren,PWrap.ren_sub,Tm.sub_ren,Tm.ren_sub,
    Tm.liftSub_succ_natural,Tm.liftSub,Tm.subst]
  rfl
lemma classPred_sub (L:LogC S) (K:QuantC S) (T G y:Tm S) (σ:SubEnv S):
    (R.classPred L K T G y).subst σ = (R.subst σ).classPred (L.subst σ) (K.subst σ)
      (T.subst σ) (G.subst (Tm.liftSub σ)) (y.subst σ):=by
  simp only [classPred,pred_sub,classBody_sub]
end ChanC
namespace PairC
variable (R:PairC S)
lemma bitBody_sub (L:LogC S) (T:Tm S) (σ:SubEnv S):
    (R.bitBody L T).subst (Tm.liftSub σ) =
      (R.subst σ).bitBody (L.subst σ) (T.subst σ):=by
  simp only [bitBody,bit_sub,sub_ren,ren_sub,LogC.sub_ren,
    LogC.ren_sub,Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub]
  rfl
lemma recBody_sub (L:LogC S) (T Q:Tm S) (σ:SubEnv S):
    (R.recBody L T Q).subst (Tm.liftSub σ) =
      (R.subst σ).recBody (L.subst σ) (T.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [recBody,rec_sub,sub_ren,ren_sub,LogC.sub_ren,
    LogC.ren_sub,Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub]
  congr 1
  congr 1
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [Function.comp_apply,Tm.liftSub,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,Tm.ren_comp]
    congr 1
end PairC
end
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
section
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled.LogC
universe u
variable {S:Type u}
lemma ren_bottom (L:LogC S) (ρ:Nat -> Nat):(L.rename ρ).bottom = L.bottom.rename ρ:=rfl
lemma sub_bottom (L:LogC S) (σ:SubEnv S):(L.subst σ).bottom = L.bottom.subst σ:=rfl
end OMA.S_wpc_barendregt_geuvers_klop.Labelled.LogC
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
universe u
variable {S:Type u} (R:PairC S)
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J:Set S} {R:PairC S} (h:R.Form L I J I)
  {T Q F t:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
  (hQ:L.Family T Q) (hF:L.Family T F)
include h hT mT hQ hF
lemma switchFamily:L.Family (R.car T) (R.switchBody L.code T Q F):=
  (h.bitBody_family hT mT).code_cond (h.recBody_family hT mT hQ) (h.recBody_family hT mT hF)
lemma switchTyped:Ty P Γ (R.switchPred L.code T Q F) (R.first.apply (R.car T)) /\
    Moded γ (R.switchPred L.code T Q F) .data:=
  (h.first.sound (h.sorted hT) (h.mode mT)).1 _ (h.switchFamily hT mT hQ hF)
lemma switchBeta (b:Bool) (ht:Ty P Γ t T) (mt:Moded γ t .data):
    EquivF P Γ γ (R.first.observe (R.car T) (R.switchPred L.code T Q F) (R.emb L.code b T t))
      ((if b then Q else F).instantiate t):=by
  let v:=R.emb L.code b T t
  have hv:=h.emb_typed hT mT b ht mt
  have hw:=h.switchTyped hT mT hQ hF
  have fw:=(h.first.sound (h.sorted hT) (h.mode mT)).2 _ _ hw.1 hw.2 hv
  have he:=h.first.cancellation (h.sorted hT) (h.mode mT) (h.switchFamily hT mT hQ hF) hv
  have e:EquivF P Γ γ (R.first.observe (R.car T) (R.switchPred L.code T Q F) v)
      (L.code.cond (R.bit L.code T v) (R.recover L.code T v Q) (R.recover L.code T v F)):=by
    rw [← bitBody_instantiate,← recBody_instantiate,← recBody_instantiate]
    simpa only [switchPred,switchBody,DWrap.cancelFormula,ite_true,Tm.instantiate,
      LogC.cond_sub,LogC.instRaise] using he
  have fb:=h.bit_formula hT mT hv.1 hv.2
  have fq:=h.rec_formula hT mT hv.1 hv.2 hQ
  have ff:=h.rec_formula hT mT hv.1 hv.2 hF
  have sign:=h.emb_bit hT mT b ht mt
  cases b with
  | true =>
    exact (L.cond_yes fb fq ff fw e sign).trans (h.emb_recovery hT mT true ht mt hQ)
  | false =>
    exact (L.cond_no fb fq ff fw e sign).trans (h.emb_recovery hT mT false ht mt hF)
end Form
end OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
universe u
variable {S:Type u} (R:PairC S)
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J:Set S} {R:PairC S} (h:R.Form L I J I)
  {T:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
include h hT mT
lemma treeSpec (n) (f:Word n -> Tm S) (hf:∀ i,L.Family T (f i)):
    (Ty P Γ (R.tree L.code T n f) (R.first.apply (layer R T n)) /\ Moded γ (R.tree L.code T n f) .data) /\
    ∀ i (t:Datum P Γ γ T),EquivF P Γ γ
      (R.first.observe (layer R T n) (R.tree L.code T n f) (addr R L.code T t n i)) ((f i).instantiate t):=by
  induction n with
  | zero => exact ⟨(h.first.sound hT mT).1 _ (hf ()),fun i t => h.first.cancellation hT mT (hf i) t.2⟩
  | succ n ih =>
    have d:_ /\ _:=⟨h.layer_sorted hT n,h.layer_mode mT n⟩
    have branch (b:Bool):=ih (fun i => f (b,i)) (fun i => hf (b,i))
    have cb (b:Bool):=h.first.evalCallback_family d.1 d.2 (branch b).1.1 (branch b).1.2
    refine ⟨h.switchTyped d.1 d.2 (cb true) (cb false),?_⟩
    rintro ⟨j,i⟩ t
    have v:=h.addrOK hT mT t n i
    have e:=h.switchBeta d.1 d.2 (cb true) (cb false) j v.1 v.2
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true,DWrap.evalCallback_instantiate] at e <;> exact e.trans ((branch _).2 i t)
end Form
end OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
universe u
variable {S:Type u} (R:PairC S)
lemma switchPred_ren (L:LogC S) (T Q F:Tm S) (ρ:Nat -> Nat):
    (R.switchPred L T Q F).rename ρ = (R.rename ρ).switchPred (L.rename ρ) (T.rename ρ) (Q.rename (Tm.liftRen ρ)) (F.rename (Tm.liftRen ρ)):=by
  simp only [switchPred,switchBody,DWrap.build_ren,DWrap.argRen,ite_true,
    LogC.cond_ren,car_ren,bitBody_ren,recBody_ren,LogC.ren_comp]
  rfl
lemma tree_ren (L:LogC S) (T:Tm S) (n) (f:Word n -> Tm S) (ρ:Nat -> Nat):
    (R.tree L T n f).rename ρ = (R.rename ρ).tree (L.rename ρ) (T.rename ρ) n (fun i => (f i).rename (Tm.liftRen ρ)):=by
  induction n with
  | zero => simp only [tree,DWrap.build_ren,DWrap.argRen,ite_true]; rfl
  | succ n ih => simp only [tree,switchPred_ren,DWrap.evalCallback_ren,layer_ren,ih]; rfl
lemma switchPred_sub (L:LogC S) (T Q F:Tm S) (σ:SubEnv S):
    (R.switchPred L T Q F).subst σ = (R.subst σ).switchPred (L.subst σ) (T.subst σ) (Q.subst (Tm.liftSub σ)) (F.subst (Tm.liftSub σ)):=by
  simp only [switchPred,switchBody,DWrap.build_sub,DWrap.argSub,ite_true,
    LogC.cond_sub,car_sub,bitBody_sub,recBody_sub,LogC.sub_ren,LogC.ren_sub]
  rfl
lemma tree_sub (L:LogC S) (T:Tm S) (n) (f:Word n -> Tm S) (σ:SubEnv S):
    (R.tree L T n f).subst σ = (R.subst σ).tree (L.subst σ) (T.subst σ) n (fun i => (f i).subst (Tm.liftSub σ)):=by
  induction n with
  | zero => simp only [tree,DWrap.build_sub,DWrap.argSub,ite_true]; rfl
  | succ n ih => simp only [tree,switchPred_sub,DWrap.evalCallback_sub,layer_sub,ih]; rfl
end OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u} {P:Specification S}
namespace PairC
variable (R:PairC S)
lemma big_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.big T).rename ρ = (R.rename ρ).big (T.rename ρ):=R.layer_ren T 4 ρ
lemma big_sub (T:Tm S) (σ:SubEnv S):
    (R.big T).subst σ = (R.subst σ).big (T.subst σ):=R.layer_sub T 4 σ
lemma bpType_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.bpType T).rename ρ = (R.rename ρ).bpType (T.rename ρ):=by
  simp only [bpType,DWrap.apply_ren,big_ren]; rfl
lemma bpType_sub (T:Tm S) (σ:SubEnv S):
    (R.bpType T).subst σ = (R.subst σ).bpType (T.subst σ):=by
  simp only [bpType,DWrap.apply_sub,big_sub]; rfl
lemma embedBody_sub (L:LogC S) (q:Fin 9) (T:Tm S) (σ:SubEnv S):
    (R.embedBody L q T).subst (Tm.liftSub σ) =
      (R.subst σ).embedBody (L.subst σ) q (T.subst σ):=by
  simp only [embedBody,tagged_sub,sub_ren,ren_sub,LogC.sub_ren,
    LogC.ren_sub,Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub]
  rfl
end PairC
namespace PairC
section
variable (R:PairC S)
lemma paramType_sub (T:Tm S) (σ:SubEnv S):
    (R.paramType T).subst σ = (R.subst σ).paramType (T.subst σ):=by
  simp only [paramType,DWrap.apply_sub,bpType_sub]; rfl
abbrev paramType_ren (T:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.paramType_sub T (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
end
variable (R:PairC S) {A B:Tm S}
lemma car_converts (h:Converts A B):Converts (R.car A) (R.car B):=
  R.second.apply_converts (R.first.apply_converts h)
lemma layer_converts (n:Nat) (h:Converts A B):Converts (R.layer A n) (R.layer B n):=by
  induction n with
  | zero => exact h
  | succ n ih => exact R.car_converts ih
lemma paramType_converts (h:Converts A B):Converts (R.paramType A) (R.paramType B):=
  R.second.apply_converts (R.first.apply_converts (R.layer_converts 4 h))
end PairC
namespace ProbeC
section
variable (R:ProbeC S)
def atType (A:Tm S):=R.funPath.apply (R.funType A)
def specialize (A v:Tm S):=Tm.app .dd v (R.lifting.inject A)
def readBody (w:Tm S):=(R.tail.rename Nat.succ).read (.app .dd (.var 0) (w.rename Nat.succ))
def observe (A v w:Tm S):=R.funPath.observe (R.funType A) (R.specialize A v) (R.readBody w)
lemma singleType_converts (R:ProbeC S) {A B:Tm S} (h:Converts A B):
    Converts (R.singleType A) (R.singleType B):=
  R.doubled.car_converts <| R.doubled.car_converts (R.doubled.paramType_converts
    (R.raw.apply_converts (R.initial.apply_converts h)))
lemma funType_converts {A B:Tm S} (h:Converts A B):Converts (R.funType A) (R.funType B):=
  .pi (R.singleType_converts h) (.refl _)
lemma atType_converts {A B:Tm S} (h:Converts A B):Converts (R.atType A) (R.atType B):=
  R.funPath.apply_converts (R.funType_converts h)
lemma at_body_convert (A:Tm S):
    Converts (R.body.instantiate (R.lifting.inject A)) (R.atType A):=by
  rw [body_instantiate]
  exact R.atType_converts (R.lifting.cancel A).converts
lemma readBody_instantiate (w f:Tm S):
    (R.readBody w).instantiate f = R.tail.read (.app .dd f w):=by
  simp only [readBody,Tm.instantiate,DataTail.read_sub,DataTail.instRaise,
    Tm.subst,Tm.single,Tm.sub_lift_single]
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g:Set S}
namespace Form
variable {R} (h:R.Form L I J k p n g)
include h
lemma at_sorted {A:Tm S} (ha:Ty P Γ A (.sort R.seed)):
    SortAt P Γ (R.atType A) J:=h.funPath.sorted (h.fun_sorted ha)
lemma at_typed {A v:Tm S} (ha:Ty P Γ A (.sort R.seed))
    (hv:Ty P Γ v R.car):Ty P Γ (R.specialize A v) (R.atType A):=by
  obtain ⟨s,hs⟩:=h.mainTriple.codomain.1
  exact (hv.application ((h.lifting.typed h.seed_sorted).1 A ha)).conversion
    (h.at_sorted ha s hs) (R.at_body_convert A)
lemma at_data {A v:Tm S} (ma:Moded γ A .data) (mv:Moded γ v .data):
    Moded γ (R.specialize A v) .data:=.app mv (h.lifting.modes.2.1 A ma)
lemma readBody_family {A w:Tm S} (_ha:Ty P Γ A (.sort R.seed))
    (hw:Ty P Γ w (R.singleType A)) (mw:Moded γ w .data):
    L.Family (R.funType A) (R.readBody w):=by
  intro Δ δ e f hf mf
  have hh:=h.rename e
  have hF:Ty P Δ f ((R.rename e.idx).funType (A.rename e.idx)):=by
    simpa only [funType_ren] using hf
  have hW:Ty P Δ (w.rename e.idx) ((R.rename e.idx).singleType (A.rename e.idx)):=by
    simpa only [singleType_ren] using e.typing hw
  have hr:=hh.tail.read_formula (hF.apply_arrow hW) (.app mf (e.moded mw))
  convert hr using 1
  simp only [readBody,DataTail.read_ren,DataTail.ren_comp,Tm.rename,Tm.ren_comp,
    Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,Function.comp_def,Tm.instantiate,
    DataTail.read_sub,Tm.subst,Tm.single,Tm.sub_ren]
  have he:(fun x => e.idx x + 1) = Nat.succ ∘ e.idx:=rfl
  rw [he,← DataTail.ren_comp,DataTail.instRaise]
  change (R.tail.rename e.idx).read (.app .dd f (w.subst (Tm.var ∘ e.idx))) = _
  rw [Tm.sub_var_ren]
  rfl
lemma observe_formula {A v w:Tm S} (ha:Ty P Γ A (.sort R.seed))
    (ma:Moded γ A .data) (hv:Ty P Γ v R.car) (mv:Moded γ v .data)
    (hw:Ty P Γ w (R.singleType A)) (mw:Moded γ w .data):
    L.Fml (R.observe A v w):=
  (h.funPath.sound (h.fun_sorted ha) (h.fun_mode ma)).2 _ _ (h.at_typed ha hv)
    (h.at_data ma mv) (h.readBody_family ha hw mw)
end Form
end
variable (R:ProbeC S)
def funBuild (A Q:Tm S):Tm S:=.lam .dd (R.singleType A) ((R.tail.rename Nat.succ).send Q)
def wrappedBuild (A Q:Tm S):=R.funPath.build (R.funType A) (R.funBuild A Q)
lemma funBuild_beta (A Q w:Tm S):
    Converts (.app .dd (R.funBuild A Q) w) (R.tail.send (Q.instantiate w)):=by
  have hh:Converts (.app .dd (R.funBuild A Q) w)
      (((R.tail.rename Nat.succ).send Q).instantiate w):=
    .rel _ _ (Beta.head .dd _ _ _)
  simpa only [Tm.instantiate,DataTail.send_sub,DataTail.instRaise] using hh
lemma funBuild_sub (A Q:Tm S) (σ:SubEnv S):
    (R.funBuild A Q).subst σ =
      (R.subst σ).funBuild (A.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [funBuild,Tm.subst,singleType_sub,DataTail.send_sub]
  simp only [subst,DataTail.sub_ren,DataTail.ren_sub]
  rfl
lemma wrappedBuild_sub (A Q:Tm S) (σ:SubEnv S):
    (R.wrappedBuild A Q).subst σ =
      (R.subst σ).wrappedBuild (A.subst σ) (Q.subst (Tm.liftSub σ)):=by
  simp only [wrappedBuild,DWrap.build_sub,funType_sub,DWrap.argSub,
    Bool.false_eq_true,ite_false,funBuild_sub]
  rfl
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g:Set S}
namespace Form
variable {R} (h:R.Form L I J k p n g)
include h
 lemma funBuild_typed {A Q:Tm S} (ha:Ty P Γ A (.sort R.seed))
    (ma:Moded γ A .data) (hQ:L.Family (R.singleType A) Q):
    Ty P Γ (R.funBuild A Q) (R.funType A) /\ Moded γ (R.funBuild A Q) .data:=by
  obtain ⟨r,hr⟩:=h.funTriple.product.1
  obtain ⟨s,hs,t,ht,hst⟩:=h.funTriple.output ▸ hr
  let e:Emb P Γ γ (R.singleType A :: Γ) (modeCons .data γ):=
    Emb.cons (h.single_sorted ha s hs) .data
  have hsend:=(h.tail.rename e).send_typed (hQ.opened (h.single_sorted ha s hs))
  refine ⟨Ty.abstraction ?_ (h.fun_sorted ha r hr),.lam (h.single_mode ma) ?_⟩
  . simpa only [DataTail.car_ren,e,Emb.cons,funType,Tm.arrow] using hsend.1
  . exact hsend.2
lemma realize {A Q:Tm S} (ha:Ty P Γ A (.sort R.seed))
    (ma:Moded γ A .data) (hQ:L.Family (R.singleType A) Q):
    let f:=R.funBuild A Q
    let v:=R.wrappedBuild A Q
    (Ty P Γ v (R.atType A) /\ Moded γ v .data) /\
    ∀ {w},Ty P Γ w (R.singleType A) -> Moded γ w .data ->
      let x:=R.tail.read (.app .dd f w)
      let y:=R.funPath.observe (R.funType A) v (R.readBody w)
      let z:=Q.instantiate w
      EquivF P Γ γ x z /\ L.Fml y /\ EquivF P Γ γ y z:=by
  have hf:=h.funBuild_typed ha ma hQ
  have ops:=h.funPath.sound (h.fun_sorted ha) (h.fun_mode ma)
  have hv:=ops.1 _ hf
  refine ⟨hv,fun {w} hw mw => ?_⟩
  have q:=hQ.instantiate hw mw
  have x:=h.tail.read_formula (hf.1.apply_arrow hw) (.app hf.2 mw)
  have body:=h.readBody_family ha hw mw
  have y:=ops.2 _ _ hv.1 hv.2 body
  obtain ⟨t,ht⟩:=L.triple.codomain.1
  have ex:=(h.tail.read_send q).preconvert (x.1 t ht) (R.tail.read_converts (R.funBuild_beta A Q w))
  refine ⟨ex,y,EquivF.trans ?_ ex⟩
  simpa only [DWrap.cancelFormula,Bool.false_eq_true,ite_false,readBody_instantiate,wrappedBuild]
    using h.funPath.cancellation (h.fun_sorted ha) (h.fun_mode ma) hf body
end Form
end ProbeC
end
universe u
variable {S:Type u} {P:Specification S}
namespace ProbeC
variable (R:ProbeC S)
def uniform (Q:Tm S):Tm S:=.lam .dd R.domain
  ((R.rename Nat.succ).wrappedBuild ((R.lifting.rename Nat.succ).project (.var 0)) Q)
lemma uniform_specialize (A Q:Tm S):
    Converts (R.specialize A (R.uniform Q))
      (R.wrappedBuild (R.lifting.project (R.lifting.inject A))
        (Q.subst (Tm.liftSub (Tm.single (R.lifting.inject A))))):=by
  have hh:Converts (R.specialize A (R.uniform Q))
      (((R.rename Nat.succ).wrappedBuild ((R.lifting.rename Nat.succ).project (.var 0)) Q).instantiate
        (R.lifting.inject A)):=.rel _ _ (Beta.head .dd _ _ _)
  simpa only [Tm.instantiate,wrappedBuild_sub,instRaise,
    PosWrap.project_sub,PosWrap.instRaise,Tm.subst,Tm.single] using hh
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g:Set S}
namespace Form
variable {R} (h:R.Form L I J k p n g)
include h
 lemma project_typed {z:Tm S} (hz:Ty P Γ z R.domain):
    Ty P Γ (R.lifting.project z) (.sort R.seed):=(h.lifting.typed h.seed_sorted).2 _ hz
 lemma project_mode {z:Tm S} (mz:Moded γ z .data):
    Moded γ (R.lifting.project z) .data:=h.lifting.modes.2.2 _ mz
 lemma raised_project {s:S} (hs:Ty P Γ R.domain (.sort s)):
    Ty P (R.domain :: Γ) ((R.lifting.rename Nat.succ).project (.var 0)) (.sort R.seed):=by
  let e:Emb P Γ γ (R.domain :: Γ) (modeCons .data γ):=Emb.cons hs .data
  apply (h.rename e).project_typed
  simpa only [domain,PosWrap.apply_ren,Tm.rename,ProbeC.rename,e,Emb.cons] using Ty.var hs
 lemma uniform_typed {Q:Tm S} {s:S} (hs:Ty P Γ R.domain (.sort s))
    (hQ:(L.rename (Emb.cons hs .data)).Family
      ((R.rename Nat.succ).singleType ((R.lifting.rename Nat.succ).project (.var 0))) Q):
    Ty P Γ (R.uniform Q) R.car /\ Moded γ (R.uniform Q) .data:=by
  let e:Emb P Γ γ (R.domain :: Γ) (modeCons .data γ):=Emb.cons hs .data
  have hh:=h.rename e
  have hb:=(hh.realize (h.raised_project hs)
    (hh.project_mode (Moded.var 0)) hQ).1
  obtain ⟨r,hr⟩:=h.mainTriple.product.1
  exact ⟨Ty.abstraction hb.1 (h.carSort r hr),.lam h.domain_mode hb.2⟩
omit h in
lemma carrierStep (V:DWrap S false) (v q:Tm S) {T U:Tm S}
    (e:Converts T U):Converts (V.observe T v q) (V.observe U v q):=by
  let body:=(V.rename Nat.succ).observe (.var 0) (v.rename Nat.succ) (q.rename (Tm.liftRen Nat.succ))
  have eqn (a:Tm S):body.instantiate a = V.observe a v q:=by
    simp only [body,Tm.instantiate,DWrap.observe_sub,DWrap.instRaise,
      Tm.subst,Tm.single,Tm.sub_lift_single,DWrap.argSub,Bool.not_false,ite_true]
    rw [Tm.sub_ren,show Tm.liftSub (Tm.single a) ∘ Tm.liftRen Nat.succ = Tm.var from by funext n; cases n <;> rfl]
    exact congrArg _ (Tm.sub_var q)
  simpa only [eqn] using e.instantiate_right body
 lemma uniform_evaluation {A Q w:Tm S}
    (ha:Ty P Γ A (.sort R.seed)) (ma:Moded γ A .data)
    (hv:Ty P Γ (R.uniform Q) R.car) (mv:Moded γ (R.uniform Q) .data)
    (hQ:L.Family (R.singleType (R.lifting.project (R.lifting.inject A)))
      (Q.subst (Tm.liftSub (Tm.single (R.lifting.inject A)))))
    (hw:Ty P Γ w (R.singleType A)) (mw:Moded γ w .data):
    EquivF P Γ γ (R.observe A (R.uniform Q) w)
      ((Q.subst (Tm.liftSub (Tm.single (R.lifting.inject A)))).instantiate w):=by
  let A':=R.lifting.project (R.lifting.inject A)
  let Q':=Q.subst (Tm.liftSub (Tm.single (R.lifting.inject A)))
  have ha':Ty P Γ A' (.sort R.seed):=h.project_typed ((h.lifting.typed h.seed_sorted).1 _ ha)
  have ma':Moded γ A' .data:=h.project_mode (h.lifting.modes.2.1 _ ma)
  have hc:Converts A' A:=(R.lifting.cancel A).converts
  obtain ⟨s,hs⟩:=h.funTriple.domain.1
  have hw':Ty P Γ w (R.singleType A'):=
    hw.conversion (h.single_sorted ha' s hs) (.symm _ _ (R.singleType_converts hc))
  have hobs:=h.observe_formula ha ma hv mv hw mw
  obtain ⟨_,hobs',ev⟩:=(h.realize ha' ma' hQ).2 hw' mw
  have hconv:Converts (R.observe A (R.uniform Q) w)
      (R.funPath.observe (R.funType A') (R.wrappedBuild A' Q') (R.readBody w)):=
    .trans _ _ _ (R.funPath.observe_converts _ _ (R.uniform_specialize A Q))
      (carrierStep _ _ _ (R.funType_converts (.symm _ _ hc)))
  obtain ⟨t,ht⟩:=L.triple.codomain.1
  exact ev.preconvert (hobs.1 t ht) hconv
end Form
end ProbeC
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
section
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
variable {S:Type u} (D:PairC S)
abbrev revD:=PairC.mk D.second D.first
abbrev path5:Word 5:=(false,false,false,false,false,())
abbrev requestType (T:Tm S):=D.first.apply (D.paramType T)
abbrev single (T:Tm S):=D.car (D.car (D.paramType T))
def store (L:LogC S) (T m c:Tm S):=(revD D).switchPred L (D.requestType T)
  (D.first.contraCallback (D.paramType T) m) (D.first.contraCallback (D.paramType T) (D.addr L T c 5 path5))
def fetch (L:LogC S) (T w:Tm S) (b:Bool) (f:Tm S):=
  D.second.observe ((revD D).car (D.requestType T)) w ((revD D).emb L b (D.requestType T) f)
def payload (U:DWrap S true) (L:LogC S) (T p:Tm S):=
  D.tree L T 5 (fun _ => U.evalCallback T p)
def next (U:DWrap S true) (L:LogC S) (T w p:Tm S):=D.fetch L T w false (D.payload U L T p)
def cont (U:DWrap S true) (L:LogC S) (T w f:Tm S):=
  (D.rename Nat.succ).next (U.rename Nat.succ) (L.rename Nat.succ) (T.rename Nat.succ) (w.rename Nat.succ) f
def access2 (U:DWrap S true) (L:LogC S) (T w f:Tm S):=
  D.fetch L T w true (D.first.build (D.paramType T) (D.cont U L T w f))
lemma store_sub (L:LogC S) (T m c:Tm S) (σ:SubEnv S):
    (D.store L T m c).subst σ = (D.subst σ).store (L.subst σ) (T.subst σ) (m.subst σ) (c.subst σ):=by
  simp only [store,requestType,switchPred_sub,DWrap.contraCallback_sub,addr_sub,paramType_sub,DWrap.apply_sub] <;> rfl
lemma fetch_sub (L:LogC S) (T w:Tm S) (b:Bool) (f:Tm S) (σ:SubEnv S):
    (D.fetch L T w b f).subst σ = (D.subst σ).fetch (L.subst σ) (T.subst σ) (w.subst σ) b (f.subst σ):=by
  simp only [fetch,requestType,DWrap.observe_sub,car_sub,emb_sub,DWrap.apply_sub,paramType_sub] <;> rfl
lemma payload_sub (U:DWrap S true) (L:LogC S) (T p:Tm S) (σ:SubEnv S):
    (D.payload U L T p).subst σ = (D.subst σ).payload (U.subst σ) (L.subst σ) (T.subst σ) (p.subst σ):=by
  simp only [payload,tree_sub,DWrap.evalCallback_sub] <;> rfl
lemma next_sub (U:DWrap S true) (L:LogC S) (T w p:Tm S) (σ:SubEnv S):
    (D.next U L T w p).subst σ = (D.subst σ).next (U.subst σ) (L.subst σ) (T.subst σ) (w.subst σ) (p.subst σ):=by
  simp only [next,requestType,fetch_sub,payload_sub] <;> rfl
lemma cont_sub (U:DWrap S true) (L:LogC S) (T w f:Tm S) (σ:SubEnv S):
    (D.cont U L T w f).subst (Tm.liftSub σ) = (D.subst σ).cont (U.subst σ) (L.subst σ) (T.subst σ) (w.subst σ) (f.subst (Tm.liftSub σ)):=by
  simp only [cont,requestType,next_sub,sub_ren,ren_sub,DWrap.sub_ren,DWrap.ren_sub,LogC.sub_ren,LogC.ren_sub,Tm.sub_ren,Tm.ren_sub] <;> rfl
lemma access2_sub (U:DWrap S true) (L:LogC S) (T w f:Tm S) (σ:SubEnv S):
    (D.access2 U L T w f).subst σ = (D.subst σ).access2 (U.subst σ) (L.subst σ) (T.subst σ) (w.subst σ) (f.subst (Tm.liftSub σ)):=by
  simp only [access2,requestType,fetch_sub,DWrap.build_sub,DWrap.argSub,ite_true,cont_sub,paramType_sub] <;> rfl
lemma store_ren (L:LogC S) (T m c:Tm S) (ρ:Nat -> Nat):
    (D.store L T m c).rename ρ = (D.rename ρ).store (L.rename ρ) (T.rename ρ) (m.rename ρ) (c.rename ρ):=
  (by have h:=D.store_sub L T m c (Tm.var ∘ ρ); simp [Tm.sub_var_ren] at h; exact h:_)
lemma cont_ren (U:DWrap S true) (L:LogC S) (T w f:Tm S) (ρ:Nat -> Nat):
    (D.cont U L T w f).rename (Tm.liftRen ρ) = (D.rename ρ).cont (U.rename ρ) (L.rename ρ) (T.rename ρ) (w.rename ρ) (f.rename (Tm.liftRen ρ)):=
  (by have h:=D.cont_sub U L T w f (Tm.var ∘ ρ); simp [Tm.sub_var_ren] at h; exact h:_)
lemma cont_open (U:DWrap S true) (L:LogC S) (T w f m:Tm S):
    (D.cont U L T w f).instantiate m = D.next U L T w (f.instantiate m):=by
  simp only [cont,Tm.instantiate,next_sub,instRaise,DWrap.instRaise,LogC.instRaise,Tm.sub_lift_single]
lemma observeScope {P:Specification S} {Γ γ C} {L:Setup P Γ γ C}
    {W A body:Tm S} (w:Datum P Γ γ W)
    (run:∀ {Δ δ} (e:Emb P Γ γ Δ δ) (z:Datum P Δ δ (A.rename e.idx)),
      Spine.Data P Δ δ (w.val.rename e.idx) (W.rename e.idx) ->
      (L.rename e).Fml ((body.rename (Tm.liftRen e.idx)).instantiate z)):L.Family A body:=
  fun _ _ e a ha ma => run e ⟨a,ha,ma⟩ ⟨e.typing w.2.1,e.moded w.2.2⟩
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J K:Set S} {D} (h:D.Form L I J I) {T:Tm S}
  (ht:SortAt P Γ T I) (mt:Moded γ T .data)
include h ht mt
lemma storeSpec (m:Datum P Γ γ (D.paramType T)) (c:Datum P Γ γ T):
  let w:=D.store L.code T m c
  (Ty P Γ w (D.single T) /\ Moded γ w .data) /\
    ∀ (b:Bool) (f:Datum P Γ γ (D.requestType T)),EquivF P Γ γ (D.fetch L.code T w b f)
      (D.first.observe (D.paramType T) f (if b then m.val else D.addr L.code T c 5 path5)):=by
  have hr:(revD D).Form L J I J:=⟨h.second,h.first⟩
  have a:=h.first.sorted (h.param_sorted ht)
  have v:=h.first.mode (h.param_mode mt)
  have cc:=h.addrOK ht mt c 5 path5
  change Spine.Data P Γ γ (D.addr L.code T c 5 path5) (D.paramType T) at cc
  have l:=h.first.contraCallback_family (h.param_sorted ht) (h.param_mode mt) m.2.1 m.2.2
  have r:=h.first.contraCallback_family (h.param_sorted ht) (h.param_mode mt) cc.1 cc.2
  refine ⟨hr.switchTyped a v l r,?_⟩
  intro b f
  have z:=hr.switchBeta a v l r b f.2.1 f.2.2
  cases b <;> simpa only [fetch,store,requestType,ite_true,ite_false,Bool.false_eq_true,DWrap.contraCallback_instantiate] using z
lemma fetchFormula (w:Datum P Γ γ (D.single T)) (b:Bool) (f:Datum P Γ γ (D.requestType T)):L.Fml (D.fetch L.code T w b f):=by
  have hr:(revD D).Form L J I J:=⟨h.second,h.first⟩
  have a:=h.first.sorted (h.param_sorted ht)
  have v:=h.first.mode (h.param_mode mt)
  exact (h.second.sound (hr.sorted a) (hr.mode v)).2 _ _ w.2.1 w.2.2 (hr.emb_typed a v b f.2.1 f.2.2)
variable {U:DWrap S true} (u:U.Form L I K)
include u
lemma payloadPath (p:Datum P Γ γ (U.apply T)):
    Spine.Data P Γ γ (D.payload U L.code T p) (D.requestType T) /\ ∀ c:Datum P Γ γ T,
      EquivF P Γ γ (D.first.observe (D.paramType T) (D.payload U L.code T p) (D.addr L.code T c 5 path5)) (U.observe T p c):=by
  have z:=h.treeSpec ht mt 5 (fun _ => U.evalCallback T p) (fun _ => u.evalCallback_family ht mt p.2.1 p.2.2)
  refine ⟨z.1,fun c => ?_⟩
  have e:=z.2 (false,false,false,false,false,()) c
  rw [DWrap.evalCallback_instantiate] at e
  exact e
lemma requestScope (w:Datum P Γ γ (D.single T)) {f:Tm S}
    (hf:DataMap P Γ γ (D.paramType T) (U.apply T) f) {s:S} (si:s ∈ I):
    L.Family (D.paramType T) (D.cont U L.code T w f):=by
  apply observeScope w
  intro Δ δ e z hw
  rw [cont_ren,cont_open]
  have p:=(hf.rename (h.param_sorted ht s si) e).apply z.2.1 z.2.2
  rw [DWrap.apply_ren] at p
  simp only [single,car_ren,paramType_ren] at hw
  have ht':SortAt P Δ (T.rename e.idx) I:=fun t hi => e.typing (ht t hi)
  have pp:=payloadPath (h.rename e) ht' (e.moded mt) (u.rename e) ⟨_,p⟩
  exact (h.rename e).fetchFormula ht' (e.moded mt) ⟨_,hw⟩ false ⟨_,pp.1⟩
lemma runAddress (w:Datum P Γ γ (D.single T)) {f:Tm S}
    (hf:DataMap P Γ γ (D.paramType T) (U.apply T) f) (hi:I.Nonempty):
    L.Fml (D.access2 U L.code T w f) /\ ∀ (m:Datum P Γ γ (D.paramType T)) (c:Datum P Γ γ T),
      w.val = D.store L.code T m c -> EquivF P Γ γ (D.access2 U L.code T w f) (U.observe T (f.instantiate m) c):=by
  obtain ⟨s,si⟩:=hi
  have cf:=requestScope h ht mt u w hf si
  have openReq:=Spine.abstract h.first (h.param_sorted ht) (h.param_mode mt) cf
  refine ⟨h.fetchFormula ht mt w true ⟨_,openReq.1⟩,?_⟩
  intro m c hw
  have z:=h.storeSpec ht mt m c
  let p:Datum P Γ γ (U.apply T):=⟨_,hf.apply m.2.1 m.2.2⟩
  have pp:=payloadPath h ht mt u p
  have head:=(openReq.2 m.2).cut
  rw [cont_open] at head
  have fetch (b) (q:Datum P Γ γ (D.requestType T)):EquivF P Γ γ (D.fetch L.code T w b q) _:=hw ▸ z.2 b q
  exact (fetch true ⟨_,openReq.1⟩).trans (head.trans ((fetch false ⟨_,pp.1⟩).trans (pp.2 c)))
lemma accessFormula (w:Datum P Γ γ (D.single T)) {f:Tm S} (hf:DataMap P Γ γ (D.paramType T) (U.apply T) f) (hi:I.Nonempty):L.Fml (D.access2 U L.code T w f):=
  (runAddress h ht mt u w hf hi).1
lemma accessBeta (m:Datum P Γ γ (D.paramType T)) (c:Datum P Γ γ T) {f:Tm S} (hf:DataMap P Γ γ (D.paramType T) (U.apply T) f) (hi:I.Nonempty):EquivF P Γ γ (D.access2 U L.code T (D.store L.code T m c) f) (U.observe T (f.instantiate m) c):=by
  have z:=h.storeSpec ht mt m c
  exact (runAddress h ht mt u ⟨_,z.1⟩ hf hi).2 m c rfl
end Form
end OMA.S_wpc_barendregt_geuvers_klop.Labelled.PairC
end
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u} {P:Specification S}
structure RelC (S:Type u) where
  probe:ProbeC S
  logical:DWrap S true
  predicate:DWrap S true
instance:CodeAction S (RelC S) where
  act c x:=⟨CodeAction.act c x.probe,CodeAction.act c x.logical,CodeAction.act c x.predicate⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace RelC
variable (R:RelC S)
def rename (ρ:Nat -> Nat):RelC S:=
  ⟨R.probe.rename ρ,R.logical.rename ρ,R.predicate.rename ρ⟩
def subst (σ:SubEnv S):RelC S:=
  ⟨R.probe.subst σ,R.logical.subst σ,R.predicate.subst σ⟩
def chan:ChanC S:=⟨R.logical,R.probe.raw,R.predicate⟩
def baseTy (A:Tm S):=R.probe.initial.apply A
def bundle (L:LogC S) (A m y:Tm S):=
  R.probe.doubled.store L (R.probe.rawType A) m (R.chan.toRaw (R.baseTy A) y)
def diamond (L:LogC S) (A m v y:Tm S):=
  R.probe.observe A v (R.bundle L A m y)
def partBody (L:LogC S) (A m v:Tm S):=
  (R.rename Nat.succ).diamond (L.rename Nat.succ) (A.rename Nat.succ)
    (m.rename Nat.succ) (v.rename Nat.succ) (.var 0)
def part (L:LogC S) (A m v:Tm S):=
  R.chan.pred (R.baseTy A) (R.partBody L A m v)
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) (I J k p n g j h:Set S)
structure Form:Prop where
  probe:R.probe.Form L I J k p n g
  chan:R.chan.Form L k j p h
end RelC
end
section
universe u
variable {S:Type u}
namespace ProbeC
variable (R:ProbeC S)
lemma sub_ren (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.rename ρ).subst σ = R.subst (σ ∘ ρ):=
  CodeAction.fuse (Fusion.sr σ ρ) R
lemma ren_sub (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.subst σ).rename ρ = R.subst (fun n => (σ n).rename ρ):=
  CodeAction.fuse (Fusion.rs σ ρ) R
lemma car_ren (ρ:Nat -> Nat):R.car.rename ρ = (R.rename ρ).car:=by
  simp only [car,body,domain,Tm.rename,DWrap.apply_ren,PosWrap.apply_ren,
    funType_ren,PosWrap.project_ren,DWrap.ren_comp,PosWrap.ren_comp,
    Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen,rename,DataTail.ren_comp]
  rfl
lemma car_sub (σ:SubEnv S):R.car.subst σ = (R.subst σ).car:=by
  simp only [car,body,domain,Tm.subst,DWrap.apply_sub,PosWrap.apply_sub,
    funType_sub,PosWrap.project_sub,DWrap.sub_ren,
    PosWrap.sub_ren,
    sub_ren,ren_sub,Tm.liftSub]
  simp only [subst,DWrap.ren_sub,PosWrap.ren_sub]
  rfl
lemma readBody_sub (w:Tm S) (σ:SubEnv S):
    (R.readBody w).subst (Tm.liftSub σ) = (R.subst σ).readBody (w.subst σ):=by
  simp only [readBody,DataTail.read_sub,DataTail.sub_ren,DataTail.ren_sub,
    Tm.subst,Tm.liftSub,Tm.sub_ren,Tm.ren_sub,subst]
  rfl
lemma observe_sub (A v w:Tm S) (σ:SubEnv S):
    (R.observe A v w).subst σ = (R.subst σ).observe (A.subst σ) (v.subst σ) (w.subst σ):=by
  simp only [observe,DWrap.observe_sub,funType_sub,specialize,Tm.subst,
    PosWrap.inject_sub,readBody_sub,DWrap.argSub,Bool.not_false,ite_true,subst]
abbrev observe_ren (A v w:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.observe_sub A v w (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
end ProbeC
namespace RelC
variable (R:RelC S)
lemma ren_comp (ρ τ:Nat -> Nat):(R.rename τ).rename ρ = R.rename (ρ ∘ τ):=
  CodeAction.fuse (Fusion.rr ρ τ) R
lemma sub_ren (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.rename ρ).subst σ = R.subst (σ ∘ ρ):=
  CodeAction.fuse (Fusion.sr σ ρ) R
lemma ren_sub (σ:SubEnv S) (ρ:Nat -> Nat):
    (R.subst σ).rename ρ = R.subst (fun n => (σ n).rename ρ):=
  CodeAction.fuse (Fusion.rs σ ρ) R
lemma instRaise (a:Tm S):(R.rename Nat.succ).subst (Tm.single a) = R:=
  CodeAction.fuse (Fusion.cancel a) R
lemma chan_ren (ρ:Nat -> Nat):(R.rename ρ).chan = R.chan.rename ρ:=rfl
lemma baseTy_ren (A:Tm S) (ρ:Nat -> Nat):
    (R.baseTy A).rename ρ = (R.rename ρ).baseTy (A.rename ρ):=
  R.probe.initial.apply_ren A ρ
lemma bundle_ren (L:LogC S) (A m y:Tm S) (ρ:Nat -> Nat):
    (R.bundle L A m y).rename ρ = (R.rename ρ).bundle (L.rename ρ) (A.rename ρ) (m.rename ρ) (y.rename ρ):=by
  simp only [bundle,PairC.store_ren,ProbeC.rawType_ren,ChanC.toRaw_ren,baseTy_ren,chan_ren]
  rfl
lemma diamond_ren (L:LogC S) (A m v y:Tm S) (ρ:Nat -> Nat):
    (R.diamond L A m v y).rename ρ = (R.rename ρ).diamond (L.rename ρ) (A.rename ρ) (m.rename ρ) (v.rename ρ) (y.rename ρ):=by
  simp only [diamond,ProbeC.observe_ren,bundle_ren,rename]
lemma partBody_ren (L:LogC S) (A m v:Tm S) (ρ:Nat -> Nat):
    (R.partBody L A m v).rename (Tm.liftRen ρ) = (R.rename ρ).partBody (L.rename ρ) (A.rename ρ) (m.rename ρ) (v.rename ρ):=by
  simp only [partBody,diamond_ren,ren_comp,LogC.ren_comp,Tm.ren_comp,Tm.rename,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen]
  rfl
lemma chan_sub (σ:SubEnv S):(R.subst σ).chan = R.chan.subst σ:=rfl
lemma baseTy_sub (A:Tm S) (σ:SubEnv S):
    (R.baseTy A).subst σ = (R.subst σ).baseTy (A.subst σ):=
  R.probe.initial.apply_sub A σ
lemma bundle_sub (L:LogC S) (A m y:Tm S) (σ:SubEnv S):
    (R.bundle L A m y).subst σ = (R.subst σ).bundle (L.subst σ) (A.subst σ) (m.subst σ) (y.subst σ):=by
  simp only [bundle,PairC.store_sub,ProbeC.rawType_sub,ChanC.toRaw_sub,baseTy_sub,chan_sub]
  rfl
lemma diamond_sub (L:LogC S) (A m v y:Tm S) (σ:SubEnv S):
    (R.diamond L A m v y).subst σ = (R.subst σ).diamond (L.subst σ) (A.subst σ) (m.subst σ) (v.subst σ) (y.subst σ):=by
  simp only [diamond,ProbeC.observe_sub,bundle_sub,subst]
lemma partBody_sub (L:LogC S) (A m v:Tm S) (σ:SubEnv S):
    (R.partBody L A m v).subst (Tm.liftSub σ) = (R.subst σ).partBody (L.subst σ) (A.subst σ) (m.subst σ) (v.subst σ):=by
  simp only [partBody,diamond_sub,sub_ren,ren_sub,LogC.sub_ren,LogC.ren_sub,Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub]
  rfl
 lemma part_sub (L:LogC S) (A m v:Tm S) (σ:SubEnv S):
    (R.part L A m v).subst σ = (R.subst σ).part (L.subst σ) (A.subst σ) (m.subst σ) (v.subst σ):=by
  simp only [part,ChanC.pred_sub,baseTy_sub,partBody_sub,chan_sub]
lemma partBody_instantiate (L:LogC S) (A m v y:Tm S):
    (R.partBody L A m v).instantiate y = R.diamond L A m v y:=by
  simp only [partBody,Tm.instantiate,diamond_sub,instRaise,LogC.instRaise,
    Tm.sub_lift_single,Tm.subst,Tm.single]
end RelC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace RelC.Form
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h)
include H
lemma rename {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ):
    (R.rename e.idx).Form (L.rename e) I J k p n g j h:=
  ⟨H.probe.rename e,H.chan.rename e⟩
lemma base_sorted {A:Tm S} (hA:Ty P Γ A (.sort R.probe.seed)):
    SortAt P Γ (R.baseTy A) k:=
  H.probe.initial.sorted (fun s hs => by cases hs; exact hA)
lemma base_mode {A:Tm S} (mA:Moded γ A .data):
    Moded γ (R.baseTy A) .data:=H.probe.initial.mode mA
lemma bundle_typed {A m y:Tm S}
    (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
    (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
    (hy:Ty P Γ y (R.chan.logTy (R.baseTy A))) (my:Moded γ y .data):
    Ty P Γ (R.bundle L.code A m y) (R.probe.singleType A) /\ Moded γ (R.bundle L.code A m y) .data:=by
  exact (H.probe.pairFormed.storeSpec (H.probe.raw_sorted hA) (H.probe.raw_mode mA) ⟨_,hm,mm⟩ ⟨_,H.chan.toRaw_typed (H.base_sorted hA) (H.base_mode mA) hy my⟩).1
lemma diamond_formula {A m v y:Tm S}
    (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
    (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
    (hv:Ty P Γ v R.probe.car) (mv:Moded γ v .data)
    (hy:Ty P Γ y (R.chan.logTy (R.baseTy A))) (my:Moded γ y .data):
    L.Fml (R.diamond L.code A m v y):=by
  have hb:=H.bundle_typed hA mA hm mm hy my
  exact H.probe.observe_formula hA mA hv mv hb.1 hb.2
end
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h)
include H
lemma partBody_family {A m v:Tm S}
    (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
    (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
    (hv:Ty P Γ v R.probe.car) (mv:Moded γ v .data):
    L.Family (R.chan.logTy (R.baseTy A)) (R.partBody L.code A m v):=by
  intro Δ δ e y hy my
  rw [partBody_ren,partBody_instantiate]
  have hA':Ty P Δ (A.rename e.idx) (.sort (R.rename e.idx).probe.seed):=by
    simpa only [Tm.rename,RelC.rename,ProbeC.rename] using e.typing hA
  have hm':Ty P Δ (m.rename e.idx) ((R.rename e.idx).probe.paramType (A.rename e.idx)):=by
    simpa only [ProbeC.paramType_ren,RelC.rename] using e.typing hm
  have hv':Ty P Δ (v.rename e.idx) (R.rename e.idx).probe.car:=by
    simpa only [ProbeC.car_ren,RelC.rename] using e.typing hv
  have hy':Ty P Δ y ((R.rename e.idx).chan.logTy ((R.rename e.idx).baseTy (A.rename e.idx))):=by
    simpa only [ChanC.logTy_ren,baseTy_ren,chan_ren] using hy
  exact (H.rename e).diamond_formula hA' (e.moded mA) hm' (e.moded mm) hv' (e.moded mv) hy' my
lemma part_typed {A m v:Tm S}
    (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
    (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
    (hv:Ty P Γ v R.probe.car) (mv:Moded γ v .data):
    Ty P Γ (R.part L.code A m v) (R.chan.predTy (R.baseTy A)) /\
      Moded γ (R.part L.code A m v) .data:=by
  obtain ⟨s,hs⟩:=H.probe.funTriple.domain.1
  exact H.chan.pred_typed (H.base_sorted hA) (H.base_mode mA)
    (H.partBody_family hA mA hm mm hv mv) (H.probe.raw_sorted hA s hs)
lemma part_evaluation {A m v y:Tm S}
    (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
    (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
    (hv:Ty P Γ v R.probe.car) (mv:Moded γ v .data)
    (hy:Ty P Γ y (R.chan.logTy (R.baseTy A))) (my:Moded γ y .data):
    EquivF P Γ γ (R.chan.eval (R.baseTy A) (R.part L.code A m v) y)
      (R.diamond L.code A m v (R.chan.round (R.baseTy A) y)):=by
  obtain ⟨s,hs⟩:=H.probe.funTriple.domain.1
  simpa only [part,partBody_instantiate] using H.chan.pred_evaluation (H.base_sorted hA) (H.base_mode mA)
    (H.partBody_family hA mA hm mm hv mv) (H.probe.raw_sorted hA s hs) hy my
end RelC.Form
end
section
universe u
variable {S:Type u}
namespace ProbeC
variable (R:ProbeC S)
lemma uniform_sub (Q:Tm S) (σ:SubEnv S):
    (R.uniform Q).subst σ = (R.subst σ).uniform (Q.subst (Tm.liftSub (Tm.liftSub σ))):=by
  simp only [uniform,Tm.subst,domain,PosWrap.apply_sub,wrappedBuild_sub,
    PosWrap.project_sub,sub_ren,ren_sub,PosWrap.sub_ren,
    Tm.liftSub]
  simp only [subst,PosWrap.ren_sub]
  rfl
end ProbeC
namespace RelC
variable (R:RelC S)
structure Frame (S:Type u) where
  r:RelC S
  l:LogC S
  y:QuantC S
  p:QuantC S
  slot:SubEnv S
namespace Frame
variable (e:Frame S)
def sub (σ:SubEnv S):Frame S:=
  ⟨e.r.subst σ,e.l.subst σ,e.y.subst σ,e.p.subst σ,fun j => (e.slot j).subst σ⟩
def ren (ρ:Nat -> Nat):Frame S:=
  ⟨e.r.rename ρ,e.l.rename ρ,e.y.rename ρ,e.p.rename ρ,fun j => (e.slot j).rename ρ⟩
def bind (v:SubEnv S):Frame S:=
  { e.ren Nat.succ with slot:=fun k => Nat.casesOn k (.var 0) (fun j => (v j).rename Nat.succ) }
lemma bind_sub (v:SubEnv S) (σ:SubEnv S):
    (e.bind v).sub (Tm.liftSub σ) = (e.sub σ).bind (fun j => (v j).subst σ):=by
  simp only [bind,sub,ren,sub_ren,ren_sub,LogC.sub_ren,LogC.ren_sub,
    QuantC.subst,QuantC.rename,PWrap.sub_ren,PWrap.ren_sub]
  congr 1; funext j; cases j <;> simp only [Tm.sub_ren,Tm.ren_sub] <;> rfl
lemma ren_sub (ρ:Nat -> Nat) (σ:SubEnv S):(e.ren ρ).sub σ = e.sub (σ ∘ ρ):=by
  simp only [ren,sub,sub_ren,LogC.sub_ren,QuantC.subst,QuantC.rename,
    PWrap.sub_ren,Tm.sub_ren]
lemma cancel (a:Tm S):(e.ren Nat.succ).sub (Tm.single a) = e:=by
  simp only [ren,sub,instRaise,LogC.instRaise,QuantC.instRaise,Tm.sub_lift_single]
lemma sub_var:e.sub Tm.var = e:=(e.ren_sub Nat.succ (Tm.single (.var 0))).symm.trans (e.cancel _)
lemma vars (ρ:Nat -> Nat):e.sub (Tm.var ∘ ρ) = e.ren ρ:=
  (e.ren_sub ρ Tm.var).symm.trans (sub_var _)
lemma plug (v:SubEnv S) (a:Tm S):(e.bind v).sub (Tm.single a) =
    { e with slot:=fun j => Nat.casesOn j a v }:=by
  simp only [bind,ren,sub,instRaise,LogC.instRaise,QuantC.instRaise]
  congr 1; funext j; cases j with
  | zero => rfl
  | succ j => exact Tm.sub_lift_single _ _
end Frame
end RelC
end
section
universe u
namespace RelC
variable {S:Type u} (R:RelC S)
def binDom (b:Bool):=bif b then R.chan.predTy R.probe.car else R.chan.logTy R.probe.car
def binPick {α:Type _} (b:Bool) (y p:α):=bif b then p else y
lemma binDom_ren (b:Bool) (ρ:Nat -> Nat):(R.binDom b).rename ρ = (R.rename ρ).binDom b:=by
  cases b <;> simp only [binDom,cond,ChanC.predTy_ren,ChanC.logTy_ren,ProbeC.car_ren,chan_ren] <;> rfl
lemma binDom_sub (b:Bool) (σ:SubEnv S):(R.binDom b).subst σ = (R.subst σ).binDom b:=by
  cases b <;> simp only [binDom,cond,ChanC.predTy_sub,ChanC.logTy_sub,ProbeC.car_sub,chan_sub] <;> rfl
lemma binPick_sub (b:Bool) (KY KP:QuantC S) (σ:SubEnv S):
    (binPick b KY KP).subst σ = binPick b (KY.subst σ) (KP.subst σ):=by cases b <;> rfl
end RelC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace RelC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
omit H in
lemma x_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {x:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)):
    Ty P Δ (x.rename e.idx) ((R.rename e.idx).chan.logTy (R.rename e.idx).probe.car):=by
  simpa only [ChanC.logTy_ren,ProbeC.car_ren,chan_ren,
    RelC.rename,RelC.chan,ChanC.rename,ProbeC.rename] using e.typing hx
end RelC.Form
namespace RelC
variable (R:RelC S)
lemma p_type_ren (ρ:Nat -> Nat):
    (R.chan.predTy R.probe.car).rename ρ =
      (R.rename ρ).chan.predTy (R.rename ρ).probe.car:=by
  simp only [ChanC.predTy_ren,ProbeC.car_ren,chan_ren]
  rfl
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
omit H in
def binRoute (b:Bool):L.Route (binPick b j h):=
  match b with | false => KY | true => KP
omit H in
lemma binRoute_code (b:Bool):(binRoute KY KP b).code = binPick b KY.code KP.code:=by cases b <;> rfl
lemma binSorted (b:Bool):SortAt P Γ (R.binDom b) (binPick b j h):=by
  cases b <;> first | exact H.chan.logical_sorted H.probe.carSort | exact H.chan.predicate_sorted H.probe.carSort
lemma binMode (b:Bool):Moded γ (R.binDom b) .data:=by
  cases b <;> first | exact H.chan.logical_mode H.probe.carMode | exact H.chan.predicate_mode H.probe.carMode
end Form
end RelC
namespace RelC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
omit H in
lemma p_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {i:Tm S}
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)):
    Ty P Δ (i.rename e.idx) ((R.rename e.idx).chan.predTy (R.rename e.idx).probe.car):=by
  simpa only [p_type_ren] using e.typing hi
omit H in
lemma predComparison_ren {Δ:Ctx S} {δ:Modes}
    (e:Emb P Γ γ Δ δ) {i c:Tm S}
    (he:Prov P Γ γ (R.chan.predCmp L.code KY.code R.probe.car i c)):
    Prov P Δ δ ((R.rename e.idx).chan.predCmp (L.rename e).code (KY.rename e).code
      (R.rename e.idx).probe.car (i.rename e.idx) (c.rename e.idx)):=by
  simpa only [ChanC.predCmp_ren,chan_ren,ProbeC.car_ren,
    Setup.code_ren,QRoute.code_ren,RelC.rename,ProbeC.rename,
    RelC.chan,ChanC.rename] using he.rename e
end RelC.Form
end
universe u
variable {S:Type u}
namespace CopyC
variable (R:CopyC S)
lemma firstType_ren (T:Tm S) (ρ:Nat -> Nat):
    (R.firstType T).rename ρ = (R.rename ρ).firstType (T.rename ρ):=by
  simp only [firstType,DWrap.apply_ren,rename]
lemma firstType_sub (T:Tm S) (σ:SubEnv S):
    (R.firstType T).subst σ = (R.subst σ).firstType (T.subst σ):=by
  simp only [firstType,DWrap.apply_sub,subst]
lemma middleType_sub (T:Tm S) (σ:SubEnv S):
    (R.middleType T).subst σ = (R.subst σ).middleType (T.subst σ):=by
  simp only [middleType,PairC.car_sub,firstType_sub,subst]
abbrev middleType_ren (T:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(R.middleType_sub T (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma car_sub (T:Tm S) (σ:SubEnv S):
    (R.car T).subst σ = (R.subst σ).car (T.subst σ):=by
  simp only [car,PairC.car_sub,middleType_sub,subst]
lemma bitInner_sub (L:LogC S) (T y:Tm S) (σ:SubEnv S):
    (R.bitInner L T y).subst σ = (R.subst σ).bitInner (L.subst σ) (T.subst σ) (y.subst σ):=by
  simp only [bitInner,PairC.rec_sub,PairC.bitBody_sub,middleType_sub,firstType_sub,subst]
lemma bitOuter_sub (L:LogC S) (T y:Tm S) (σ:SubEnv S):
    (R.bitOuter L T y).subst σ = (R.subst σ).bitOuter (L.subst σ) (T.subst σ) (y.subst σ):=by
  simp only [bitOuter,PairC.bit_sub,middleType_sub,subst]
lemma observe_sub (L:LogC S) (T y a:Tm S) (σ:SubEnv S):
    (R.observe L T y a).subst σ = (R.subst σ).observe (L.subst σ) (T.subst σ) (y.subst σ) (a.subst σ):=by
  simp only [observe,PairC.rec_sub,PairC.recBody_sub,DWrap.contraCallback_sub,middleType_sub,firstType_sub,subst]
lemma tagged_sub (L:LogC S) (t:Fin 3) (T x:Tm S) (σ:SubEnv S):
    (R.tagged L t T x).subst σ = (R.subst σ).tagged (L.subst σ) t (T.subst σ) (x.subst σ):=by
  simp only [tagged,PairC.emb_sub,DWrap.reencode_sub,middleType_sub,firstType_sub,subst]
end CopyC
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled
section
namespace PairC
universe u
variable {S:Type u} (R:PairC S)
def rot:PairC S:=⟨R.second,R.first⟩
def reader (U:DWrap S true) (L:LogC S) (T:Tm S) (n) (f:Word n -> Tm S):=
  R.tree L T n (fun i => U.evalCallback T (f i))
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J K:Set S} {R:PairC S} (h:R.Form L I J I)
  {T:Tm S} (hT:SortAt P Γ T I) (mT:Moded γ T .data)
include h hT mT
lemma readerSpec {U:DWrap S true} (hU:U.Form L I K) (n) (f:Word n -> Datum P Γ γ (U.apply T)):
    (Ty P Γ (R.reader U L.code T n (fun i => (f i).val)) (R.first.apply (R.layer T n)) /\
      Moded γ (R.reader U L.code T n (fun i => (f i).val)) .data) /\
    ∀ i (x:Datum P Γ γ T),EquivF P Γ γ
      (R.first.observe (R.layer T n) (R.reader U L.code T n (fun i => (f i).val)) (R.addr L.code T x n i))
      (U.observe T (f i) x):=by
  have a:=h.treeSpec hT mT n _ (fun i => hU.evalCallback_family hT mT (f i).2.1 (f i).2.2)
  exact ⟨a.1,fun i x => by simpa only [reader,DWrap.evalCallback_instantiate] using a.2 i x⟩
end Form
def key (U:DWrap S true) (L:LogC S) (t:Fin 8) (T p:Tm S):=
  R.rot.tagged L (queryTag t) (R.first.apply T) (U.reencode R.first T p)
def ask (U:DWrap S true) (L:LogC S) (t:Fin 8) (T m p:Tm S):=
  R.second.observe (R.bpType T) m (R.key U L t T p)
end PairC
end
section
universe u
variable {S:Type u}
namespace PairC
variable (R:PairC S)
def askBody (U:DWrap S true) (L:LogC S) (t:Fin 8) (T m:Tm S):=
  ((R.second.evalCallback (R.bpType T) m).compose (R.rot.embedBody L (queryTag t) (R.first.apply T))).compose
    (U.reencodeBody R.first T)
lemma askOpen (U:DWrap S true) (L:LogC S) (t:Fin 8) (T m p:Tm S):
    (R.askBody U L t T m).instantiate p = R.ask U L t T m p:=by
  simp only [askBody,Tm.compose_instantiate,DWrap.evalCallback_instantiate,embedBody_instantiate,
    DWrap.reencodeBody_instantiate,ask,key]
end PairC
namespace RelC
variable (R:RelC S)
def rotatedQuery (L:LogC S) (t:Fin 7) (A m:Tm S):=
  R.probe.doubled.askBody R.predicate L t.castSucc (R.probe.rawType A) m
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S} (H:R.Form L I J k p n g j h)
  {A m:Tm S} (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
  (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
include H hA mA hm mm
lemma rotatedFamily (hh:h.Nonempty) (t:Fin 7):
    L.Family (R.chan.predTy (R.baseTy A)) (R.rotatedQuery L.code t A m):=by
  obtain ⟨s,hs⟩:=H.probe.mainTriple.product.1
  obtain ⟨a,ha⟩:=hh
  have d:=H.probe.pairFormed
  have r:R.probe.doubled.rot.Form L k p k:=⟨d.second,d.first⟩
  have ht:=H.probe.raw_sorted hA
  have mt:=H.probe.raw_mode mA
  have f:=d.second.evalCallback_family (d.bp_sorted ht) (d.bp_mode mt) hm mm
  have e:=r.embedBody_map (d.first.sorted ht) (d.first.mode mt) (queryTag t.castSucc) (d.first.sorted ht s hs)
  have v:=H.chan.predicate.sorted ht a ha
  exact (f.compose e (d.first.sorted ht s hs)).compose (H.chan.predicate.reencode_map d.first ht mt v) v
end Form
end RelC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace RelC
variable (R:RelC S)
lemma rotatedQuery_ren (L:LogC S) (t:Fin 7) (A m:Tm S) (ρ:Nat -> Nat):
    (R.rotatedQuery L t A m).rename (Tm.liftRen ρ) = (R.rename ρ).rotatedQuery (L.rename ρ) t (A.rename ρ) (m.rename ρ):=by
  simp only [rotatedQuery,PairC.askBody,Tm.compose_ren,DWrap.evalCallback_ren,PairC.bpType_ren,PairC.embedBody_ren,DWrap.apply_ren,DWrap.reencodeBody_ren,ProbeC.rawType_ren]; rfl
lemma rotatedQuery_sub (L:LogC S) (t:Fin 7) (A m:Tm S) (σ:SubEnv S):
    (R.rotatedQuery L t A m).subst (Tm.liftSub σ) = (R.subst σ).rotatedQuery (L.subst σ) t (A.subst σ) (m.subst σ):=by
  simp only [rotatedQuery,PairC.askBody,Tm.compose_sub,DWrap.evalCallback_sub,PairC.bpType_sub,PairC.embedBody_sub,DWrap.apply_sub,DWrap.reencodeBody_sub,ProbeC.rawType_sub]; rfl
end RelC
end
end OMA.S_wpc_barendregt_geuvers_klop.Labelled
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u}
structure ObsC (S:Type u) where
  rel:RelC S
  inner:PairC S
  outer:PairC S
instance:CodeAction S (ObsC S) where
  act c x:=⟨CodeAction.act c x.rel,CodeAction.act c x.inner,CodeAction.act c x.outer⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace ObsC
variable (O:ObsC S)
def rename (ρ:Nat -> Nat):ObsC S:=
  ⟨O.rel.rename ρ,O.inner.rename ρ,O.outer.rename ρ⟩
def subst (σ:SubEnv S):ObsC S:=
  ⟨O.rel.subst σ,O.inner.subst σ,O.outer.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    O.subst (Tm.var ∘ ρ) = O.rename ρ:=CodeAction.varRen O ρ rfl
def copies:CopyC S:=⟨O.rel.logical,O.rel.probe.raw,O.inner,O.outer⟩
def car:=O.copies.car O.rel.probe.car
def tagged (L:LogC S) (t:Fin 3) (x:Tm S):=
  O.copies.tagged L t O.rel.probe.car x
def bitInner (L:LogC S) (y:Tm S):=O.copies.bitInner L O.rel.probe.car y
def bitOuter (L:LogC S) (y:Tm S):=O.copies.bitOuter L O.rel.probe.car y
lemma sub_ren (σ:SubEnv S) (ρ:Nat -> Nat):
    (O.rename ρ).subst σ = O.subst (σ ∘ ρ):=
  CodeAction.fuse (Fusion.sr σ ρ) O
lemma ren_sub (σ:SubEnv S) (ρ:Nat -> Nat):
    (O.subst σ).rename ρ = O.subst (fun i => (σ i).rename ρ):=
  CodeAction.fuse (Fusion.rs σ ρ) O
lemma instRaise (a:Tm S):(O.rename Nat.succ).subst (Tm.single a) = O:=
  CodeAction.fuse (Fusion.cancel a) O
lemma copies_sub (σ:SubEnv S):O.copies.subst σ = (O.subst σ).copies:=rfl
lemma car_sub (σ:SubEnv S):
    (O.car ).subst σ = (O.subst σ).car :=by
  simp only [car,CopyC.car_sub,copies_sub,ProbeC.car_sub,subst,RelC.subst,ProbeC.subst]
  try rfl
abbrev car_ren (ρ:Nat -> Nat):=
  (by have h:=(O.car_sub (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma tagged_sub (L:LogC S) (t:Fin 3) (x:Tm S) (σ:SubEnv S):
    (O.tagged L t x).subst σ = (O.subst σ).tagged (L.subst σ) t (x.subst σ):=by
  simp only [tagged,CopyC.tagged_sub,copies_sub,ProbeC.car_sub,subst,RelC.subst,ProbeC.subst]
  try rfl
abbrev tagged_ren (L:LogC S) (t:Fin 3) (x:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(O.tagged_sub L t x (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma bitInner_sub (L:LogC S) (y:Tm S) (σ:SubEnv S):
    (O.bitInner L y).subst σ = (O.subst σ).bitInner (L.subst σ) (y.subst σ):=by
  simp only [bitInner,CopyC.bitInner_sub,copies_sub,ProbeC.car_sub,subst,RelC.subst,ProbeC.subst]
  try rfl
lemma bitOuter_sub (L:LogC S) (y:Tm S) (σ:SubEnv S):
    (O.bitOuter L y).subst σ = (O.subst σ).bitOuter (L.subst σ) (y.subst σ):=by
  simp only [bitOuter,CopyC.bitOuter_sub,copies_sub,ProbeC.car_sub,subst,RelC.subst,ProbeC.subst]
  try rfl
end ObsC
end
section
universe u
structure SpecC (S:Type u) where
  obs:ObsC S
  type:Tm S
instance:CodeAction S (SpecC S) where
  act c x:=⟨CodeAction.act c x.obs,CodeAction.act c x.type⟩
  fuse h x:=by cases x; simp only [CodeAction.fuse h]
namespace SpecC
variable {S:Type u} (B:SpecC S)
def rename (ρ:Nat -> Nat):SpecC S:=⟨B.obs.rename ρ,B.type.rename ρ⟩
def subst (σ:SubEnv S):SpecC S:=⟨B.obs.subst σ,B.type.subst σ⟩
@[simp] lemma changeVar (ρ:Nat -> Nat):
    B.subst (Tm.var ∘ ρ) = B.rename ρ:=CodeAction.varRen B ρ rfl
lemma ren_comp (ρ τ:Nat -> Nat):(B.rename ρ).rename τ = B.rename (τ ∘ ρ):=
  CodeAction.fuse (Fusion.rr τ ρ) B
lemma sub_ren (σ:SubEnv S) (ρ:Nat -> Nat):(B.rename ρ).subst σ = B.subst (σ ∘ ρ):=
  CodeAction.fuse (Fusion.sr σ ρ) B
lemma ren_sub (σ:SubEnv S) (ρ:Nat -> Nat):(B.subst σ).rename ρ = B.subst (fun n => (σ n).rename ρ):=
  CodeAction.fuse (Fusion.rs σ ρ) B
lemma instRaise (a:Tm S):(B.rename Nat.succ).subst (Tm.single a) = B:=
  CodeAction.fuse (Fusion.cancel a) B
def rel:=B.obs.rel
def baseTy:=B.rel.baseTy B.type
def xType:=B.rel.chan.logTy B.rel.probe.car
def yType:=B.obs.car
def predType:=B.rel.chan.predTy B.baseTy
def xPredType:=B.rel.chan.predTy B.rel.probe.car
def ev (v y:Tm S):=B.rel.chan.eval B.baseTy v y
inductive Support where
  | invariant
  | tagged (pair:Bool) (tag:Fin 3)
def rPredStep (L:LogC S) (_KY _KP:QuantC S) (v x:Tm S):=
  B.ev v (B.obs.tagged L 1 x)
def rPredBody (L:LogC S) (KY KP:QuantC S) (v:Tm S):=
  (B.rename Nat.succ).rPredStep (L.rename Nat.succ) (KY.rename Nat.succ) (KP.rename Nat.succ) (v.rename Nat.succ) (.var 0)
def rPred (L:LogC S) (KY KP:QuantC S) (v:Tm S):=
  B.rel.chan.pred B.rel.probe.car (B.rPredBody L KY KP v)
lemma baseTy_ren (ρ:Nat -> Nat):(B.baseTy ).rename ρ = (B.rename ρ).baseTy :=by
  simp only [baseTy,RelC.baseTy_ren,rename,rel,ObsC.rename,RelC.rename]
  try rfl
lemma baseTy_sub (σ:SubEnv S):(B.baseTy ).subst σ = (B.subst σ).baseTy :=by
  simp only [baseTy,RelC.baseTy_sub,subst,rel,ObsC.subst,RelC.subst]
  try rfl
lemma xType_ren (ρ:Nat -> Nat):(B.xType ).rename ρ = (B.rename ρ).xType :=by
  simp only [xType,ChanC.logTy_ren,ProbeC.car_ren,rename,rel,ObsC.rename,RelC.chan,RelC.rename]
  try rfl
lemma xType_sub (σ:SubEnv S):(B.xType ).subst σ = (B.subst σ).xType :=by
  simp only [xType,ChanC.logTy_sub,ProbeC.car_sub,subst,rel,ObsC.subst,RelC.chan,RelC.subst]
  try rfl
lemma yType_ren (ρ:Nat -> Nat):(B.yType ).rename ρ = (B.rename ρ).yType :=by
  simp only [yType,ObsC.car_ren,rename,ObsC.rename,RelC.rename]
  try rfl
lemma yType_sub (σ:SubEnv S):(B.yType ).subst σ = (B.subst σ).yType :=by
  simp only [yType,ObsC.car_sub,subst,ObsC.subst,RelC.subst]
  try rfl
lemma predType_ren (ρ:Nat -> Nat):(B.predType ).rename ρ = (B.rename ρ).predType :=by
  simp only [predType,ChanC.predTy_ren,baseTy_ren,rename,rel,ObsC.rename,RelC.chan,RelC.rename]
  try rfl
lemma xPredType_ren (ρ:Nat -> Nat):(B.xPredType ).rename ρ = (B.rename ρ).xPredType :=by
  simp only [xPredType,ChanC.predTy_ren,ProbeC.car_ren,rename,rel,ObsC.rename,RelC.chan,RelC.rename]
  try rfl
lemma xPredType_sub (σ:SubEnv S):(B.xPredType ).subst σ = (B.subst σ).xPredType :=by
  simp only [xPredType,ChanC.predTy_sub,ProbeC.car_sub,subst,rel,ObsC.subst,RelC.chan,RelC.subst]
  try rfl
lemma ev_sub (v y:Tm S) (σ:SubEnv S):(B.ev v y).subst σ = (B.subst σ).ev (v.subst σ) (y.subst σ):=by
  simp only [ev,ChanC.eval_sub,baseTy_sub,subst,rel,ObsC.subst,RelC.chan,RelC.subst]
  try rfl
structure PEnv (S:Type u) where
  b:SpecC S
  l:LogC S
  y:QuantC S
  k:QuantC S
  v:Tm S
  x:Tm S
namespace PEnv
variable (e:PEnv S)
def sub (σ:SubEnv S):PEnv S:=⟨e.b.subst σ,e.l.subst σ,e.y.subst σ,e.k.subst σ,e.v.subst σ,e.x.subst σ⟩
def ren (ρ:Nat -> Nat):PEnv S:=⟨e.b.rename ρ,e.l.rename ρ,e.y.rename ρ,e.k.rename ρ,e.v.rename ρ,e.x.rename ρ⟩
lemma subRen (σ:SubEnv S) (ρ:Nat -> Nat):(e.ren ρ).sub σ = e.sub (σ ∘ ρ):=by
  simp only [ren,sub,sub_ren,LogC.sub_ren,QuantC.subst,QuantC.rename,PWrap.sub_ren,Tm.sub_ren]
lemma cancel (a:Tm S):(e.ren Nat.succ).sub (Tm.single a) = e:=by
  simp only [ren,sub,instRaise,LogC.instRaise,QuantC.instRaise,Tm.sub_lift_single]
lemma varRen (ρ:Nat -> Nat):e.sub (Tm.var ∘ ρ) = e.ren ρ:=by
  have idSub (z:PEnv S):z.sub Tm.var = z:=by
    exact (z.subRen (Tm.single (.var 0)) Nat.succ).symm.trans (z.cancel (.var 0))
  exact (e.subRen Tm.var ρ).symm.trans (idSub _)
end PEnv
end SpecC
end
universe u
variable {S:Type u} {P:Specification S}
namespace ObsC
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (O:ObsC S) (L:Setup P Γ γ C) (I J k p n g j h:Set S)
structure Form:Prop where
  rel:O.rel.Form L I J k p n g j h
  inner:O.inner.Form L p k p
  outer:O.outer.Form L p k j
namespace Form
variable {O L I J k p n g j h} (H:O.Form L I J k p n g j h)
    (KY:L.Route j) (KP:L.Route h)
include H
lemma rename {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ):
    (O.rename e.idx).Form (L.rename e) I J k p n g j h:=
  ⟨H.rel.rename e,H.inner.rename e,H.outer.rename e⟩
lemma copies_formed:O.copies.Form L k j p k p k j:=
  ⟨H.rel.chan.logical,H.rel.probe.raw,H.inner,H.outer⟩
lemma carSort:SortAt P Γ O.car j:=
  H.outer.sorted (H.inner.sorted (H.rel.probe.raw.sorted H.rel.probe.carSort))
lemma carMode:Moded γ O.car .data:=
  H.outer.mode (H.inner.mode (H.rel.probe.raw.mode H.rel.probe.carMode))
lemma tagged_typed {x:Tm S} (t:Fin 3)
    (hx:Ty P Γ x (O.rel.chan.logTy O.rel.probe.car)) (mx:Moded γ x .data):
    Ty P Γ (O.tagged L.code t x) O.car /\ Moded γ (O.tagged L.code t x) .data:=
  H.copies_formed.tagged_typed H.rel.probe.carSort H.rel.probe.carMode t hx mx
lemma bitInner_formula {y:Tm S} (hy:Ty P Γ y O.car) (my:Moded γ y .data):
    L.Fml (O.bitInner L.code y):=
  H.copies_formed.bitInner_formula H.rel.probe.carSort H.rel.probe.carMode hy my
lemma bitOuter_formula {y:Tm S} (hy:Ty P Γ y O.car) (my:Moded γ y .data):
    L.Fml (O.bitOuter L.code y):=
  H.copies_formed.bitOuter_formula H.rel.probe.carSort H.rel.probe.carMode hy my
end Form
end ObsC
namespace ObsC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {O:ObsC S}
    (H:O.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
omit H in
lemma car_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {y:Tm S}
    (hy:Ty P Γ y O.car):Ty P Δ (y.rename e.idx) (O.rename e.idx).car:=by
  simpa only [car_ren] using e.typing hy
end ObsC.Form
end S_wpc_barendregt_geuvers_klop.Labelled
namespace S_wpc_barendregt_geuvers_klop.Labelled.Setup
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} (L:Setup P Γ γ C) {A A' B B':Tm S}
lemma iff_equivalent (hA:L.Fml A) (hA':L.Fml A')
    (hB:L.Fml B) (hB':L.Fml B')
    (eA:EquivF P Γ γ A A') (eB:EquivF P Γ γ B B'):
    EquivF P Γ γ (L.iff A B) (L.iff A' B'):=by
  apply L.equivalent_of_iff (L.iff_formula hA hB) (L.iff_formula hA' hB')
  refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.atom 1),.equiv (.atom 2) (.atom 3)] (.iff (.iff (.atom 0) (.atom 2)) (.iff (.atom 1) (.atom 3))) rfl ⟨eA,eB,trivial⟩ <;> assumption
lemma imp_equivalent (hA:L.Fml A) (hA':L.Fml A')
    (hB:L.Fml B) (hB':L.Fml B')
    (eA:EquivF P Γ γ A A') (eB:EquivF P Γ γ B B'):
    EquivF P Γ γ (L.imp A B) (L.imp A' B'):=by
  apply L.equivalent_of_iff (L.imp_formula hA hB) (L.imp_formula hA' hB')
  refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.atom 1),.equiv (.atom 2) (.atom 3)] (.iff (.imp (.atom 0) (.atom 2)) (.imp (.atom 1) (.atom 3))) rfl ⟨eA,eB,trivial⟩ <;> assumption
lemma signed_agree (b:Bool) (hA:L.Fml A) (hB:L.Fml B)
    (ha:Prov P Γ γ (L.code.sign b A)) (hb:Prov P Γ γ (L.code.sign b B)):
    EquivF P Γ γ A B:=by
  apply L.equivalent_of_iff hA hB
  cases b
  . change Prov P Γ γ (L.neg A) at ha
    change Prov P Γ γ (L.neg B) at hb
    refine L.cert ![⟨_,?_⟩,⟨_,?_⟩] [.fact (.neg (.atom 0)),.fact (.neg (.atom 1))] (.iff (.atom 0) (.atom 1)) rfl ⟨ha,hb,trivial⟩ <;> assumption
  . change Prov P Γ γ A at ha
    change Prov P Γ γ B at hb
    refine L.cert ![⟨_,?_⟩,⟨_,?_⟩] [.fact (.atom 0),.fact (.atom 1)] (.iff (.atom 0) (.atom 1)) rfl ⟨ha,hb,trivial⟩ <;> assumption
end S_wpc_barendregt_geuvers_klop.Labelled.Setup
namespace S_wpc_barendregt_geuvers_klop.Labelled
universe u
variable {S:Type u} {P:Specification S}
namespace ObsC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {O:ObsC S}
    (H:O.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma tagged_bitInner {x:Tm S} (t:Fin 3)
    (hx:Ty P Γ x (O.rel.chan.logTy O.rel.probe.car)) (mx:Moded γ x .data):
    Prov P Γ γ (L.code.sign (t == 1) (O.bitInner L.code (O.tagged L.code t x))):=
  H.copies_formed.tagged_bitInner H.rel.probe.carSort H.rel.probe.carMode t hx mx
lemma tagged_bitOuter {x:Tm S} (t:Fin 3)
    (hx:Ty P Γ x (O.rel.chan.logTy O.rel.probe.car)) (mx:Moded γ x .data):
    Prov P Γ γ (L.code.sign (t == 2) (O.bitOuter L.code (O.tagged L.code t x))):=
  H.copies_formed.tagged_bitOuter H.rel.probe.carSort H.rel.probe.carMode t hx mx
end ObsC.Form
namespace SpecC
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (B:SpecC S) (L:Setup P Γ γ C) (I J k p n g j h:Set S)
structure Form:Prop where
  obs:B.obs.Form L I J k p n g j h
  type_sorted:Ty P Γ B.type (.sort B.rel.probe.seed)
  type_mode:Moded γ B.type .data
  shape:B.yType = B.rel.chan.logTy B.baseTy
  outer_second_shape:B.obs.outer.second = B.rel.logical
  outer_first_shape:B.obs.outer.first.apply (B.obs.copies.middleType B.rel.probe.car) = B.baseTy
namespace Form
variable {B L I J k p n g j h} (H:B.Form L I J k p n g j h)
    (KY:L.Route j) (KP:L.Route h)
include H
lemma rename {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ):
    (B.rename e.idx).Form (L.rename e) I J k p n g j h:=by
  refine ⟨H.obs.rename e,e.typing H.type_sorted,e.moded H.type_mode,?_,?_,?_⟩
  . have hh:=congrArg (Tm.rename e.idx) H.shape
    simpa only [yType_ren,ChanC.logTy_ren,baseTy_ren,SpecC.rename,
      rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hh
  . exact congrArg (DWrap.rename e.idx) H.outer_second_shape
  . have hh:=congrArg (Tm.rename e.idx) H.outer_first_shape
    simpa only [DWrap.apply_ren,CopyC.middleType_ren,ProbeC.car_ren,
      baseTy_ren,SpecC.rename,rel,ObsC.rename,ObsC.copies,
      RelC.rename,PairC.rename,CopyC.rename,ProbeC.rename] using hh
lemma relFormed:B.rel.Form L I J k p n g j h:=H.obs.rel
lemma base_sorted:SortAt P Γ B.baseTy k:=H.relFormed.base_sorted H.type_sorted
lemma base_mode:Moded γ B.baseTy .data:=H.relFormed.base_mode H.type_mode
lemma y_sorted:SortAt P Γ B.yType j:=H.obs.carSort
lemma y_mode:Moded γ B.yType .data:=H.obs.carMode
lemma x_sorted:SortAt P Γ B.xType j:=H.relFormed.chan.logical_sorted H.relFormed.probe.carSort
lemma x_mode:Moded γ B.xType .data:=H.relFormed.chan.logical_mode H.relFormed.probe.carMode
lemma ev_formula {v y:Tm S} (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data):L.Fml (B.ev v y):=by
  exact H.relFormed.chan.eval_formula H.base_sorted H.base_mode hv mv (H.shape ▸ hy) my
lemma tagged_typed {x:Tm S} (t:Fin 3) (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    Ty P Γ (B.obs.tagged L.code t x) B.yType /\ Moded γ (B.obs.tagged L.code t x) .data:=
  H.obs.tagged_typed t hx mx
end Form
end
end SpecC
end S_wpc_barendregt_geuvers_klop.Labelled
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u} {P:Specification S}
namespace SpecC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
omit H in
lemma v_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {v:Tm S}
    (hv:Ty P Γ v B.predType):Ty P Δ (v.rename e.idx) (B.rename e.idx).predType:=by
  simpa only [predType_ren] using e.typing hv
omit H in
lemma y_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {v:Tm S}
    (hv:Ty P Γ v B.yType):Ty P Δ (v.rename e.idx) (B.rename e.idx).yType:=by
  simpa only [yType_ren] using e.typing hv
omit H in
lemma x_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {v:Tm S}
    (hv:Ty P Γ v B.xType):Ty P Δ (v.rename e.idx) (B.rename e.idx).xType:=by
  simpa only [xType_ren] using e.typing hv
omit H in
lemma comparison_ren {Δ:Ctx S} {δ:Modes}
    (e:Emb P Γ γ Δ δ) {v c:Tm S}
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.baseTy v c)):
    Prov P Δ δ ((B.rename e.idx).rel.chan.predCmp (L.rename e).code (KY.rename e).code
      (B.rename e.idx).baseTy (v.rename e.idx) (c.rename e.idx)):=by
  simpa only [ChanC.predCmp_ren,baseTy_ren,Setup.code_ren,QRoute.code_ren,
    SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,
    ChanC.rename,ProbeC.rename] using he.rename e
lemma ev_compare {v c y:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hc:Ty P Γ c B.predType) (mc:Moded γ c .data)
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.baseTy v c)):
    EquivF P Γ γ (B.ev v y) (B.ev c y):=
  H.relFormed.chan.predCmp_elim H.base_sorted H.base_mode KY hv mv hc mc (H.shape ▸ hy) my he
end SpecC.Form
namespace SpecC
variable (B:SpecC S)
lemma rel_ren (ρ:Nat -> Nat):(B.rel.rename ρ) = (B.rename ρ).rel:=rfl
end SpecC
end
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
end
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled
section
namespace SpecC
universe u
variable {S:Type u} (B:SpecC S)
open PairC
variable (L:LogC S) (KY KP:QuantC S)
def backAndForth (v:Tm S):=(B.rel.probe.doubled).first.reencode B.rel.predicate (B.rel.probe.rawType B.type) ((B.rel.predicate).reencode (B.rel.probe.doubled).first (B.rel.probe.rawType B.type) v)
lemma backAndForth_ren (v:Tm S) (ρ):(B.backAndForth v).rename ρ = (B.rename ρ).backAndForth (v.rename ρ):=by
  simp only [backAndForth,DWrap.reencode_ren,ProbeC.rawType_ren]; rfl
end SpecC
end
section
namespace SpecC
universe u
variable {S:Type u} (B:SpecC S)
open PairC
namespace Form
variable {B} {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g j h:Set S} (H:B.Form L I J k p n g j h)
  (KY:L.Route j) (KP:L.Route h)
include H
variable {v:Tm S} (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
include hv mv
omit hv mv in
lemma roundChannel:(ChanC.mk B.rel.predicate (B.rel.probe.doubled).first (B.rel.probe.doubled).second).Form L p h k p:=
  ⟨H.relFormed.chan.predicate,(H.relFormed.probe.pairFormed).first,(H.relFormed.probe.pairFormed).second⟩
lemma roundPred_typed:Ty P Γ (B.backAndForth v) B.predType /\ Moded γ (B.backAndForth v) .data:=
  H.roundChannel.round_typed (H.relFormed.probe.raw_sorted H.type_sorted) (H.relFormed.probe.raw_mode H.type_mode) hv mv
lemma roundPred_at {y:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    EquivF P Γ γ (B.ev (B.backAndForth v) y) (B.ev v y):=by
  have a:=(H.relFormed).chan.toRaw_typed H.base_sorted H.base_mode (H.shape ▸ hy) my
  exact H.roundChannel.primitive_round (H.relFormed.probe.raw_sorted H.type_sorted) (H.relFormed.probe.raw_mode H.type_mode) hv mv a.1 a.2
lemma roundPred_compare:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.baseTy (B.backAndForth v) v):=by
  have hd:=H.roundPred_typed hv mv
  apply H.relFormed.chan.predCmp_intro H.base_sorted H.base_mode KY hd.1 hd.2 hv mv
  intro Δ δ e y hy my
  simp only [backAndForth_ren]
  have hy':Ty P Δ y (B.rename e.idx).yType:=by
    rw [(H.rename e).shape]
    simpa only [baseTy_ren,SpecC.rename,rel,ObsC.rename,RelC.chan,
      RelC.rename,ChanC.rename,ProbeC.rename] using hy
  simpa only [ev,baseTy_ren,Setup.code_ren,SpecC.rename,rel,ObsC.rename,
    RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using
    (H.rename e).roundPred_at (v_typed_ren (B:=B) e hv) (e.moded mv) hy' my
end Form
end SpecC
end
section
universe u
variable {S:Type u}
class ProbeSem (S:Type u) where
  act:RelC S -> LogC S -> QuantC S -> QuantC S -> Tm S -> Tm S
  ren (R L Y K i ρ):(act R L Y K i).rename ρ = act (R.rename ρ) (L.rename ρ) (Y.rename ρ) (K.rename ρ) (i.rename ρ)
  sub (R L Y K i σ):(act R L Y K i).subst σ = act (R.subst σ) (L.subst σ) (Y.subst σ) (K.subst σ) (i.subst σ)
  typed {P:Specification S} {Γ γ C} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (Y:L.Route j) (K:L.Route h)
    {i:Tm S} (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data):
    Ty P Γ (act R L.code Y.code K.code i) R.probe.car /\ Moded γ (act R L.code Y.code K.code i) .data
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace RelC
variable (R:RelC S)
def at_le (L:LogC S) (KY KP:QuantC S) (i x:Tm S):=
  R.logical.observe R.probe.car x (ProbeSem.act R L KY KP i)
lemma at_le_ren (L:LogC S) (KY KP:QuantC S) (i x:Tm S) (ρ:Nat -> Nat):
    (R.at_le L KY KP i x).rename ρ = (R.rename ρ).at_le (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (i.rename ρ) (x.rename ρ):=
  by simp only [at_le,DWrap.observe_ren,ProbeC.car_ren,ProbeSem.ren]; rfl
lemma at_le_sub (L:LogC S) (KY KP:QuantC S) (i x:Tm S) (σ:SubEnv S):
    (R.at_le L KY KP i x).subst σ = (R.subst σ).at_le (L.subst σ) (KY.subst σ) (KP.subst σ) (i.subst σ) (x.subst σ):=
  by simp only [at_le,DWrap.observe_sub,ProbeC.car_sub,ProbeSem.sub]; rfl
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma at_le_formula {i x:Tm S}
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data)
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data):
    L.Fml (R.at_le L.code KY.code KP.code i x):=by
  have ht:=Q.typed H KY KP hi mi
  exact (H.chan.logical.sound H.probe.carSort H.probe.carMode).2 _ _ hx mx ht
end Form
end RelC
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace RelC
variable (R:RelC S)
namespace KF
inductive V:List Bool -> Bool -> Type where
  | z:V (b :: T) b
  | s:V T b -> V (c :: T) b
def V.idx:V T b -> Nat | .z => 0 | .s v => v.idx + 1
inductive F:List Bool -> Type where
  | le:V T true -> V T false -> F T
  | test:V T true -> V T false -> F T
  | cmp:V T true -> V T true -> F T
  | imp:F T -> F T -> F T
  | iff:F T -> F T -> F T
  | all (b):F (b :: T) -> F T
def cons {α} (a:α) (v:Nat -> α) (j:Nat):α:=Nat.casesOn j a v
abbrev extF (e:Frame S) (a:Tm S):Frame S:={e with slot:=cons a e.slot}
def ev (f:F T) (e:Frame S):Tm S:=match f with
  | .le i x => e.r.at_le e.l e.y e.p (e.slot i.idx) (e.slot x.idx)
  | .test i x => e.r.chan.eval e.r.probe.car (e.slot i.idx) (e.slot x.idx)
  | .cmp i c => e.r.chan.predCmp e.l e.y e.r.probe.car (e.slot i.idx) (e.slot c.idx)
  | .imp a b => e.l.imp (ev a e) (ev b e)
  | .iff a b => e.l.iff (ev a e) (ev b e)
  | .all b a => (binPick b e.y e.p).all (e.r.binDom b) (ev a (e.bind e.slot))
lemma fusion (f:F T) (e:Frame S) (σ:SubEnv S):
    (ev f e).subst σ = ev f (e.sub σ):=by
  induction f generalizing e σ with
  | all b a ih => simp only [ev,QuantC.all_sub,binDom_sub,binPick_sub,ih,Frame.bind_sub]; rfl
  | _ => simp_all only [ev,at_le_sub,ChanC.eval_sub,ChanC.predCmp_sub,
      ProbeC.car_sub,chan_sub,LogC.imp_sub,LogC.iff_sub,Frame.sub] <;> rfl
lemma renLaw (f:F T) (e:Frame S) (ρ:Nat -> Nat):(ev f e).rename ρ = ev f (e.ren ρ):=by
  simpa only [Frame.vars,← Tm.sub_ren,Tm.sub_var] using fusion f e (Tm.var ∘ ρ)
lemma opening (f:F (b :: T)) (e:Frame S) (a:Tm S):
    (ev f (e.bind e.slot)).instantiate a = ev f (extF e a):=
  (fusion f _ _).trans (congrArg (ev f) (e.plug _ a))
lemma bodyRen (f:F (b :: T)) (e:Frame S) (ρ:Nat -> Nat):
    (ev f (e.bind e.slot)).rename (Tm.liftRen ρ) = ev f ((e.ren ρ).bind (e.ren ρ).slot):=by
  have hv:Tm.liftSub ((@Tm.var S) ∘ ρ) = Tm.var ∘ Tm.liftRen ρ:=by funext j; cases j <;> rfl
  change _ = ev f ((e.ren ρ).bind (fun j => (e.slot j).rename ρ))
  simpa only [hv,Frame.vars,← Tm.sub_ren,Tm.sub_var] using
    (fusion f (e.bind e.slot) (Tm.liftSub (Tm.var ∘ ρ))).trans (congrArg (ev f) (e.bind_sub _ _))
def X (x y:V T false):F T:=.all true (.iff (.le .z (.s x)) (.le .z (.s y)))
def E (i:V T true) (x y:V T false):F T:=.imp (X x y) (.iff (.test i x) (.test i y))
def A (x:V T false) (i c:V T true):F T:=.imp (.cmp i c) (.iff (.le i x) (.le c x))
def step:(b:Bool) -> F [b,b,!b]
  | false => E (.s (.s .z)) (.s .z) .z
  | true => A (.s (.s .z)) (.s .z) .z
abbrev xb:F [true,false,false]:=.iff (.le .z (.s .z)) (.le .z (.s (.s .z)))
abbrev xc:F [false,false]:=.all true xb
abbrev ba (b):F [b,!b]:=.all b (step b)
abbrev bi (b):F [!b]:=.all b (ba b)
end KF
end RelC
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace RelC
variable (R:RelC S)
namespace KF
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {R:RelC S}
abbrev Entry (P:Specification S) (Γ:Ctx S) (γ:Modes) (R:RelC S) (b:Bool) (a:Tm S):=
  Ty P Γ a (R.binDom b) /\ Moded γ a .data
def Env (P:Specification S) (Γ:Ctx S) (γ:Modes) (R:RelC S):List Bool -> (SubEnv S) -> Prop
  | [],_ => True
  | b::T,v => Entry P Γ γ R b (v 0) /\ Env P Γ γ R T (v ∘ Nat.succ)
omit Q in
lemma lookup (i:V T b) {v} (h:Env P Γ γ R T v):Entry P Γ γ R b (v i.idx):=by
  induction i generalizing v with
  | z => exact h.1
  | s _ ih => exact ih h.2
omit Q in
lemma future {Δ δ} (e:Emb P Γ γ Δ δ) {v} (h:Env P Γ γ R T v):
    Env P Δ δ (R.rename e.idx) T (fun j => (v j).rename e.idx):=by
  induction T generalizing v with
  | nil => trivial
  | cons b T ih => exact ⟨⟨by simpa only [binDom_ren] using e.typing h.1.1,e.moded h.1.2⟩,ih h.2⟩
variable {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
abbrev frame (v:SubEnv S):Frame S:=⟨R,L.code,KY.code,KP.code,v⟩
variable {v:SubEnv S}
lemma familyOf (b:Bool) (f:F (b :: T)) (v:SubEnv S)
    (hf:∀ Δ δ (e:Emb P Γ γ Δ δ) a,Entry P Δ δ (R.rename e.idx) b a ->
      (L.rename e).Fml (ev f (extF (((frame (R:=R) KY KP) v).ren e.idx) a))):
    L.Family (R.binDom b) (ev f (((frame (R:=R) KY KP) v).bind v)):=by
  intro Δ δ e a ha ma
  rw [bodyRen,opening]
  exact hf Δ δ e a ⟨by simpa only [binDom_ren] using ha,ma⟩
include H
open Form
lemma formation (f:F T) (hv:Env P Γ γ R T v):L.Fml (ev f ((frame (R:=R) KY KP) v)):=by
  induction f generalizing Γ γ R v with
  | le i x => exact H.at_le_formula KY KP (lookup i hv).1 (lookup i hv).2 (lookup x hv).1 (lookup x hv).2
  | test i x => exact H.chan.eval_formula H.probe.carSort H.probe.carMode (lookup i hv).1 (lookup i hv).2 (lookup x hv).1 (lookup x hv).2
  | cmp i c => exact H.chan.predCmp_formula H.probe.carSort H.probe.carMode KY (lookup i hv).1 (lookup i hv).2 (lookup c hv).1 (lookup c hv).2
  | imp a b ia ib => exact L.imp_formula (ia H KY KP hv) (ib H KY KP hv)
  | iff a b ia ib => exact L.iff_formula (ia H KY KP hv) (ib H KY KP hv)
  | all b f ih =>
    obtain ⟨s,hs⟩:=(binRoute KY KP b).triple.domain.1
    unfold ev; change L.Fml ((binPick b KY.code KP.code).all _ _); rw [← binRoute_code]
    apply L.all_formula_family _ (H.binSorted b) (H.binMode b) (H.binSorted b s hs)
    apply familyOf KY KP b f v
    intro Δ δ e a ha
    exact ih (H.rename e) (KY.rename e) (KP.rename e) (v:=cons a (fun j => (v j).rename e.idx)) ⟨ha,future e hv⟩
lemma family (f:F (b :: T)) (hv:Env P Γ γ R T v):
    L.Family (R.binDom b) (ev f (((frame (R:=R) KY KP) v).bind v)):=by
  apply familyOf KY KP b f v
  intro Δ δ e a ha
  exact formation (H.rename e) (KY.rename e) (KP.rename e) f (v:=cons a (fun j => (v j).rename e.idx)) ⟨ha,future e hv⟩
lemma allIn (f:F (b :: T)) (hv:Env P Γ γ R T v)
    (pf:∀ Δ δ (e:Emb P Γ γ Δ δ) a,Entry P Δ δ (R.rename e.idx) b a ->
      Prov P Δ δ (ev f (extF (((frame (R:=R) KY KP) v).ren e.idx) a))):Prov P Γ γ (ev (.all b f) ((frame (R:=R) KY KP) v)):=by
  obtain ⟨s,hs⟩:=(binRoute KY KP b).triple.domain.1
  change Prov _ _ _ ((binPick b KY.code KP.code).all _ _); rw [← binRoute_code]
  apply L.all_intro_future _ (H.binSorted b) (H.binMode b) (H.binSorted b s hs) (family H KY KP f hv)
  intro Δ δ e a ha ma
  rw [bodyRen,opening]; exact pf Δ δ e a ⟨by simpa only [binDom_ren] using ha,ma⟩
lemma allOut (f:F (b :: T)) (hv:Env P Γ γ R T v) {a} (ha:Entry P Γ γ R b a)
    (pf:Prov P Γ γ (ev (.all b f) ((frame (R:=R) KY KP) v))):Prov P Γ γ (ev f (extF ((frame (R:=R) KY KP) v) a)):=by
  obtain ⟨s,hs⟩:=(binRoute KY KP b).triple.domain.1
  change Prov _ _ _ ((binPick b KY.code KP.code).all _ _) at pf; rw [← binRoute_code] at pf
  exact opening f ((frame (R:=R) KY KP) v) a ▸ L.all_elim_family _ (H.binSorted b) (H.binMode b) (H.binSorted b s hs) (family H KY KP f hv) ha.1 ha.2 pf
lemma iffRule (a b:F T) (hv:Env P Γ γ R T v):
    Prov P Γ γ (ev (.iff a b) ((frame (R:=R) KY KP) v)) ↔ EquivF P Γ γ (ev a ((frame (R:=R) KY KP) v)) (ev b ((frame (R:=R) KY KP) v)):=
  ⟨L.equivalent_of_iff (formation H KY KP a hv) (formation H KY KP b hv),
   L.iff_of_equivalent (formation H KY KP a hv) (formation H KY KP b hv)⟩
lemma impIn (a b:F T) (hv:Env P Γ γ R T v)
    (pf:∀ Δ δ (e:Emb P Γ γ Δ δ),Prov P Δ δ (ev a (((frame (R:=R) KY KP) v).ren e.idx)) -> Prov P Δ δ (ev b (((frame (R:=R) KY KP) v).ren e.idx))):
    Prov P Γ γ (ev (.imp a b) ((frame (R:=R) KY KP) v)):=by
  apply L.imp_intro_future (formation H KY KP a hv) (formation H KY KP b hv)
  simpa only [renLaw] using pf
lemma impOut (a b:F T) (hv:Env P Γ γ R T v):Prov P Γ γ (ev (.imp a b) ((frame (R:=R) KY KP) v)) ->
    Prov P Γ γ (ev a ((frame (R:=R) KY KP) v)) -> Prov P Γ γ (ev b ((frame (R:=R) KY KP) v)):=L.imp_elim (formation H KY KP a hv) (formation H KY KP b hv)
end KF
end RelC
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace RelC
variable (R:RelC S)
open KF
def at_leBody (L:LogC S) (KY KP:QuantC S) (x:Tm S):=
  (R.rename Nat.succ).at_le (L.rename Nat.succ) (KY.rename Nat.succ) (KP.rename Nat.succ) (.var 0) (x.rename Nat.succ)
def at_xCompareBody (L:LogC S) (KY KP:QuantC S) (x y:Tm S):=
  (L.rename Nat.succ).iff (R.at_leBody L KY KP x) (R.at_leBody L KY KP y)
def at_xCompare (L:LogC S) (KY KP:QuantC S) (x y:Tm S):=
  KP.all (R.chan.predTy R.probe.car) (R.at_xCompareBody L KY KP x y)
lemma at_xCompareBody_ren (L:LogC S) (KY KP:QuantC S) (x y:Tm S) (ρ:Nat -> Nat):
    (R.at_xCompareBody L KY KP x y).rename (Tm.liftRen ρ) =
      (R.rename ρ).at_xCompareBody (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (x.rename ρ) (y.rename ρ):=by exact bodyRen xb ⟨R,L,KY,KP,(KF.cons x (fun _ => y))⟩ ρ
lemma at_xCompareBody_instantiate (L:LogC S) (KY KP:QuantC S) (x y i:Tm S):
    (R.at_xCompareBody L KY KP x y).instantiate i = L.iff (R.at_le L KY KP i x) (R.at_le L KY KP i y):=by exact opening xb ⟨R,L,KY,KP,(KF.cons x (fun _ => y))⟩ i
lemma at_xCompare_ren (L:LogC S) (KY KP:QuantC S) (x y:Tm S) (ρ:Nat -> Nat):
    (R.at_xCompare L KY KP x y).rename ρ =
      (R.rename ρ).at_xCompare (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (x.rename ρ) (y.rename ρ):=by exact renLaw xc ⟨R,L,KY,KP,(KF.cons x (fun _ => y))⟩ ρ
def at_binary (b:Bool) (L:LogC S) (KY KP:QuantC S) (i:Tm S):=
  ev (bi b) ⟨R,L,KY,KP,fun _ => i⟩
abbrev at_extensional (L:LogC S) (KY KP:QuantC S) (i:Tm S):=R.at_binary false L KY KP i
abbrev at_valid (L:LogC S) (KY KP:QuantC S) (x:Tm S):=R.at_binary true L KY KP x
lemma at_binary_ren (b:Bool) (L:LogC S) (KY KP:QuantC S) (i:Tm S) (ρ:Nat -> Nat):
    (R.at_binary b L KY KP i).rename ρ =
      (R.rename ρ).at_binary b (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (i.rename ρ):=by
  exact renLaw (bi b) ⟨R,L,KY,KP,(fun _ => i)⟩ ρ
lemma at_binary_sub (b:Bool) (L:LogC S) (KY KP:QuantC S) (i:Tm S) (σ:SubEnv S):
    (R.at_binary b L KY KP i).subst σ =
      (R.subst σ).at_binary b (L.subst σ) (KY.subst σ) (KP.subst σ) (i.subst σ):=by
  exact fusion (bi b) ⟨R,L,KY,KP,(fun _ => i)⟩ σ
lemma at_extensional_ren (L:LogC S) (KY KP:QuantC S) (i:Tm S) (ρ:Nat -> Nat):
    (R.at_extensional L KY KP i).rename ρ = (R.rename ρ).at_extensional (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (i.rename ρ):=
  R.at_binary_ren false L KY KP i ρ
lemma at_valid_ren (L:LogC S) (KY KP:QuantC S) (x:Tm S) (ρ:Nat -> Nat):
    (R.at_valid L KY KP x).rename ρ = (R.rename ρ).at_valid (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (x.rename ρ):=
  R.at_binary_ren true L KY KP x ρ
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma at_xCompareBody_family {x y:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data):
    L.Family (R.chan.predTy R.probe.car) (R.at_xCompareBody L.code KY.code KP.code x y):=by exact KF.family H KY KP (v:=(KF.cons x (fun _ => y))) xb ⟨⟨hx,mx⟩,⟨hy,my⟩,trivial⟩
lemma at_xCompare_formula {x y:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data):
    L.Fml (R.at_xCompare L.code KY.code KP.code x y):=by exact formation H KY KP (v:=(KF.cons x (fun _ => y))) xc ⟨⟨hx,mx⟩,⟨hy,my⟩,trivial⟩
lemma at_xCompare_elim {x y i:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data)
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data)
    (he:Prov P Γ γ (R.at_xCompare L.code KY.code KP.code x y)):
    EquivF P Γ γ (R.at_le L.code KY.code KP.code i x) (R.at_le L.code KY.code KP.code i y):=by
  exact (iffRule H KY KP (T:=[true,false,false]) (v:=(KF.cons i (KF.cons x (fun _ => y)))) (.le .z (.s .z)) (.le .z (.s (.s .z))) ⟨⟨hi,mi⟩,⟨hx,mx⟩,⟨hy,my⟩,trivial⟩).1 (allOut H KY KP (v:=(KF.cons x (fun _ => y))) xb ⟨⟨hx,mx⟩,⟨hy,my⟩,trivial⟩ ⟨hi,mi⟩ he)
abbrev Agree (x y:Tm S):=∀ Δ δ (e:Emb P Γ γ Δ δ) i,
  Ty P Δ i ((R.rename e.idx).binDom true) -> Moded δ i .data ->
  EquivF P Δ δ ((R.rename e.idx).at_le (L.rename e).code (KY.rename e).code (KP.rename e).code i (x.rename e.idx)) ((R.rename e.idx).at_le (L.rename e).code (KY.rename e).code (KP.rename e).code i (y.rename e.idx))
lemma compareLaw {x y:Tm S} (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data):
    Prov P Γ γ ((R.at_xCompare L.code KY.code KP.code) x y) ↔ Agree (R:=R) KY KP x y:=by
  unfold Agree
  simp only [← binDom_ren]
  apply L.sectionRule KP (H.binSorted true) (H.binMode true) (H.at_xCompareBody_family KY KP hx mx hy my)
  intro Δ δ e i hi mi
  rw [at_xCompareBody_ren,at_xCompareBody_instantiate]
  have t:Ty P Δ i ((R.rename e.idx).binDom true):=by simpa only [binDom_ren] using hi
  have read {v} (hv:Ty P Γ v (R.chan.logTy R.probe.car)) (mv:Moded γ v .data):=(H.rename e).at_le_formula (KY.rename e) (KP.rename e) t mi (x_typed_ren (R:=R) e hv) (e.moded mv)
  exact ⟨(L.rename e).equivalent_of_iff (read hx mx) (read hy my),(L.rename e).iff_of_equivalent (read hx mx) (read hy my)⟩
lemma at_xCompare_intro {x y:Tm S} (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data):Agree (R:=R) KY KP x y -> Prov P Γ γ ((R.at_xCompare L.code KY.code KP.code) x y):=(H.compareLaw KY KP hx mx hy my).2
lemma at_xCompare_refl {x:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data):
    Prov P Γ γ (R.at_xCompare L.code KY.code KP.code x x):=by
  apply H.at_xCompare_intro KY KP hx mx hx mx
  intro Δ δ e i hi mi
  exact ((H.rename e).at_le_formula (KY.rename e) (KP.rename e) hi mi
    (x_typed_ren (R:=R) e hx) (e.moded mx)).equivalent_refl
lemma at_xCompare_symm {x y:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data)
    (he:Prov P Γ γ (R.at_xCompare L.code KY.code KP.code x y)):
    Prov P Γ γ (R.at_xCompare L.code KY.code KP.code y x):=by
  apply H.at_xCompare_intro KY KP hy my hx mx
  intro Δ δ e i hi mi
  exact ((H.compareLaw KY KP hx mx hy my).1 he Δ δ e i hi mi).symm
lemma at_binary_formula (b:Bool) {i:Tm S}
    (hi:Ty P Γ i (R.binDom (!b))) (mi:Moded γ i .data):
    L.Fml (R.at_binary b L.code KY.code KP.code i):=by
  exact formation H KY KP (v:=(fun _ => i)) (bi b) ⟨⟨hi,mi⟩,trivial⟩
lemma observe₂ (b) {i x y:Tm S} (hi:(Entry P Γ γ R) (!b) i) (hx:(Entry P Γ γ R) b x) (hy:(Entry P Γ γ R) b y)
    (p:(Prov P Γ γ) (R.at_binary b L.code KY.code KP.code i)):
    (Prov P Γ γ) (ev (step b) ((frame (R:=R) KY KP) (cons y (cons x (fun _ => i))))):=
  allOut H KY KP (step b) (v:=cons x (fun _ => i)) ⟨hx,hi,trivial⟩ hy
    (allOut H KY KP (ba b) (v:=fun _ => i) ⟨hi,trivial⟩ hx p)
variable {b:Bool} {i x:Tm S}
abbrev guardF:(b:Bool) -> F [b,b,!b]
  | false => X (.s .z) .z
  | true => .cmp (.s .z) .z
abbrev viewF:(b:Bool) -> V [b,b,!b] b -> F [b,b,!b]
  | false,x => .test (.s (.s .z)) x
  | true,i => .le i (.s (.s .z))
lemma read₂ (b) {i x y:Tm S} (hi:(Entry P Γ γ R) (!b) i) (hx:(Entry P Γ γ R) b x) (hy:(Entry P Γ γ R) b y)
    (p:(Prov P Γ γ) (R.at_binary b L.code KY.code KP.code i)):
    let f:=(frame (R:=R) KY KP) (cons y (cons x (((fun (a:Tm S) => fun _:Nat => a)) i)))
    (Prov P Γ γ) (ev (guardF b) f) -> EquivF P Γ γ (ev (viewF b (.s .z)) f) (ev (viewF b .z) f):=by
  let v:=cons y (cons x (((fun (a:Tm S) => fun _:Nat => a)) i))
  have hv:Env P Γ γ R [b,b,!b] v:=⟨hy,hx,hi,trivial⟩
  have hp:=H.observe₂ KY KP b hi hx hy p
  have hstep:step b = .imp (guardF b) (.iff (viewF b (.s .z)) (viewF b .z)):=by cases b <;> rfl
  rw [hstep] at hp
  exact fun hg => (iffRule H KY KP _ _ hv).1 (impOut H KY KP _ _ hv hp hg)
lemma at_extensional_elim {i x y:Tm S}
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data)
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hy:Ty P Γ y (R.chan.logTy R.probe.car)) (my:Moded γ y .data)
    (he:Prov P Γ γ (R.at_extensional L.code KY.code KP.code i))
    (hr:Prov P Γ γ (R.at_xCompare L.code KY.code KP.code x y)):
    EquivF P Γ γ (R.chan.eval R.probe.car i x) (R.chan.eval R.probe.car i y):=
  H.read₂ KY KP false ⟨hi,mi⟩ ⟨hx,mx⟩ ⟨hy,my⟩ he hr
lemma at_valid_elim {x i c:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data)
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data)
    (hc:Ty P Γ c (R.chan.predTy R.probe.car)) (mc:Moded γ c .data)
    (hv:Prov P Γ γ (R.at_valid L.code KY.code KP.code x))
    (he:Prov P Γ γ (R.chan.predCmp L.code KY.code R.probe.car i c)):
    EquivF P Γ γ (R.at_le L.code KY.code KP.code i x) (R.at_le L.code KY.code KP.code c x):=
  H.read₂ KY KP true ⟨hx,mx⟩ ⟨hi,mi⟩ ⟨hc,mc⟩ hv he
lemma write₂ (b:Bool) {i} (hi:Entry P Γ γ R (!b) i)
    (test:∀ Δ δ (e:Emb P Γ γ Δ δ) x y,Entry P Δ δ (R.rename e.idx) b x -> Entry P Δ δ (R.rename e.idx) b y ->
      let f:=frame (L:=L.rename e) (R:=R.rename e.idx) (KY.rename e) (KP.rename e) (cons y (cons x (fun _ => i.rename e.idx)))
      Prov P Δ δ (ev (guardF b) f) -> EquivF P Δ δ (ev (viewF b (.s .z)) f) (ev (viewF b .z) f)):
    Prov P Γ γ (R.at_binary b L.code KY.code KP.code i):=by
  apply allIn H KY KP (ba b) (v:=fun _ => i) ⟨hi,trivial⟩
  intro Δ δ e x hx
  let u:=cons x (fun _ => i.rename e.idx)
  have hu:Env P Δ δ _ [b,!b] u:=⟨hx,future e (T:=[!b]) (v:=fun _ => i) ⟨hi,trivial⟩⟩
  apply allIn (H.rename e) (KY.rename e) (KP.rename e) (step b) hu
  intro Θ θ f y hy
  let v:=cons y (fun j => (u j).rename f.idx)
  have hv:Env P Θ θ _ [b,b,!b] v:=⟨hy,future f hu⟩
  have hs:step b = .imp (guardF b) (.iff (viewF b (.s .z)) (viewF b .z)):=by cases b <;> rfl
  rw [hs]
  apply impIn ((H.rename e).rename f) ((KY.rename e).rename f) ((KP.rename e).rename f) _ _ hv
  intro Λ modes d hg
  apply (iffRule (((H.rename e).rename f).rename d) (((KY.rename e).rename f).rename d) (((KP.rename e).rename f).rename d) (viewF b (.s .z)) (viewF b .z) (future d hv)).2
  have hv':=future d hv
  let g:=(e.comp f).comp d
  let w:=cons (y.rename d.idx) (cons ((x.rename f.idx).rename d.idx) (fun _ => i.rename g.idx))
  have slots:(fun j => (v j).rename d.idx) = w:=by
    funext j; cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => exact by simp only [w,v,u,cons,g,Emb.comp,Tm.ren_comp]
  have eq:(frame (L:=((L.rename e).rename f).rename d) (R:=((R.rename e.idx).rename f.idx).rename d.idx) (((KY.rename e).rename f).rename d) (((KP.rename e).rename f).rename d) (fun j => (v j).rename d.idx)) =
      frame (R:=R.rename g.idx) (L:=L.rename g) (KY.rename g) (KP.rename g) w:=by
    rw [slots]; unfold frame
    change (⟨_,_,((KY.code.rename e.idx).rename f.idx).rename d.idx,((KP.code.rename e.idx).rename f.idx).rename d.idx,w⟩:Frame S) = ⟨_,_,KY.code.rename g.idx,KP.code.rename g.idx,w⟩
    simp only [g,Emb.comp,Setup.code_ren,RelC.ren_comp,LogC.ren_comp,QuantC.ren_comp]
  rw [eq]; apply test _ _ g
  . simpa only [g,Emb.comp,RelC.ren_comp] using (show Entry _ _ _ _ b ((x.rename f.idx).rename d.idx) from hv'.2.1)
  . simpa only [g,Emb.comp,RelC.ren_comp] using (show Entry _ _ _ _ b (y.rename d.idx) from hv'.1)
  . rw [← eq]; exact hg
lemma extTransfer {i c:Tm S}
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data) (hc:Entry P Γ γ R true c)
    (hs:∀ Δ δ (g:Emb P Γ γ Δ δ) y,Entry P Δ δ (R.rename g.idx) false y ->
      EquivF P Δ δ ((R.rename g.idx).chan.eval (R.rename g.idx).probe.car (i.rename g.idx) y)
        ((R.rename g.idx).chan.eval (R.rename g.idx).probe.car (c.rename g.idx) y))
    (ext:Prov P Γ γ (R.at_extensional L.code KY.code KP.code i)):
    Prov P Γ γ (R.at_extensional L.code KY.code KP.code c):=by
  apply H.write₂ KY KP false hc
  intro Δ δ g x y dx dy
  dsimp only
  intro cmp
  have ex:=ext.rename g
  rw [at_extensional_ren] at ex
  exact (hs _ _ g x dx).symm.trans (((H.rename g).at_extensional_elim (KY.rename g) (KP.rename g)
    (p_typed_ren (R:=R) g hi) (g.moded mi) dx.1 dx.2 dy.1 dy.2 ex cmp).trans (hs _ _ g y dy))
lemma at_extensional_respect {i c:Tm S}
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data)
    (hc:Ty P Γ c (R.chan.predTy R.probe.car)) (mc:Moded γ c .data)
    (he:Prov P Γ γ (R.chan.predCmp L.code KY.code R.probe.car i c)):
    EquivF P Γ γ (R.at_extensional L.code KY.code KP.code i) (R.at_extensional L.code KY.code KP.code c):=by
  have hs Δ δ (e:Emb P Γ γ Δ δ) Θ θ (g:Emb P Δ δ Θ θ) y (d:Entry P Θ θ ((R.rename e.idx).rename g.idx) false y):=
    ((H.rename e).rename g).chan.predCmp_elim ((H.rename e).rename g).probe.carSort ((H.rename e).rename g).probe.carMode
      ((KY.rename e).rename g) (p_typed_ren (R:=R.rename e.idx) g (p_typed_ren (R:=R) e hi)) (g.moded (e.moded mi))
      (p_typed_ren (R:=R.rename e.idx) g (p_typed_ren (R:=R) e hc)) (g.moded (e.moded mc)) d.1 d.2
      (predComparison_ren (R:=R.rename e.idx) (L:=L.rename e) (KY.rename e) g (predComparison_ren (R:=R) (L:=L) KY e he))
  apply (H.at_binary_formula KY KP false hi mi).equivalent_of_future (H.at_binary_formula KY KP false hc mc) <;>
    intro Δ δ e ext <;> rw [at_extensional_ren] at ext ⊢
  . exact (H.rename e).extTransfer (KY.rename e) (KP.rename e) (p_typed_ren (R:=R) e hi) (e.moded mi)
      ⟨p_typed_ren (R:=R) e hc,e.moded mc⟩ (hs Δ δ e) ext
  . exact (H.rename e).extTransfer (KY.rename e) (KP.rename e) (p_typed_ren (R:=R) e hc) (e.moded mc)
      ⟨p_typed_ren (R:=R) e hi,e.moded mi⟩ (fun Θ θ g y d => (hs Δ δ e Θ θ g y d).symm) ext
end Form
end RelC
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace ObsC
variable (O:ObsC S)
section
variable (L:LogC S) (KY KP:QuantC S)
def at_observe (i y:Tm S):=
  O.copies.observe L O.rel.probe.car y (ProbeSem.act O.rel L KY KP i)
lemma at_observe_sub (i y:Tm S) (σ:SubEnv S):
    ((O.at_observe L KY KP) i y).subst σ = (O.subst σ).at_observe (L.subst σ) (KY.subst σ) (KP.subst σ) (i.subst σ) (y.subst σ):=by
  rw [at_observe,CopyC.observe_sub,ProbeSem.sub,ProbeC.car_sub]; rfl
def readAt (pair:Bool) (i y z:Tm S):=
  if pair then L.iff ((O.at_observe L KY KP) i y) ((O.at_observe L KY KP) i z) else (O.at_observe L KY KP) i y
def readBody (pair:Bool) (y z:Tm S):=
  (O.rename Nat.succ).readAt (L.rename Nat.succ) (KY.rename Nat.succ) (KP.rename Nat.succ)
    pair (.var 0) (y.rename Nat.succ) (z.rename Nat.succ)
lemma readSub (b i y z σ):(O.readAt L KY KP b i y z).subst σ =
    (O.subst σ).readAt (L.subst σ) (KY.subst σ) (KP.subst σ) b (i.subst σ) (y.subst σ) (z.subst σ):=by
  cases b <;> simp [readAt,LogC.iff_sub,at_observe_sub]
lemma bodySub (b y z σ):((O.readBody L KY KP) b y z).subst (Tm.liftSub σ) =
    (O.subst σ).readBody (L.subst σ) (KY.subst σ) (KP.subst σ) b (y.subst σ) (z.subst σ):=by
  simp only [readBody,readSub,sub_ren,ren_sub,LogC.sub_ren,LogC.ren_sub,QuantC.subst,QuantC.rename,PWrap.sub_ren,PWrap.ren_sub,Tm.sub_ren,Tm.ren_sub]; rfl
abbrev bodyRen (b y z) (ρ:Nat -> Nat):=(by have h:=(O.bodySub L KY KP b y z (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma bodyOpen (b y z i):((O.readBody L KY KP) b y z).instantiate i = O.readAt L KY KP b i y z:=by
  simp only [readBody,Tm.instantiate,readSub,instRaise,LogC.instRaise,QuantC.instRaise,Tm.sub_lift_single]; rfl
inductive Feature where | inner | outer | every (pair:Bool) | conj (a b:Feature)
def feature (y z:Tm S):Feature -> Tm S
  | .inner => L.iff (O.bitInner L y) (O.bitInner L z)
  | .outer => L.iff (O.bitOuter L y) (O.bitOuter L z)
  | .every b => KP.all (O.rel.binDom true) ((O.readBody L KY KP) b y z)
  | .conj a b => L.conj (feature y z a) (feature y z b)
lemma featureSub (f y z σ):(O.feature L KY KP y z f).subst σ =
    (O.subst σ).feature (L.subst σ) (KY.subst σ) (KP.subst σ) (y.subst σ) (z.subst σ) f:=by
  induction f <;> simp_all only [feature,LogC.iff_sub,LogC.conj_sub,bitInner_sub,bitOuter_sub,QuantC.all_sub,RelC.binDom_sub,bodySub]; rfl
abbrev full:Feature:=.conj .inner (.conj .outer (.every true))
def at_compareBody (y z:Tm S):=(O.readBody L KY KP) true y z
abbrev at_compare (y z:Tm S):=O.feature L KY KP y z (.every true)
def at_ae (y z:Tm S):=O.feature L KY KP y z full
lemma at_compareBody_sub (y z:Tm S) (σ:SubEnv S):
    (O.at_compareBody L KY KP y z).subst (Tm.liftSub σ) = (O.subst σ).at_compareBody (L.subst σ) (KY.subst σ) (KP.subst σ) (y.subst σ) (z.subst σ):=
  O.bodySub L KY KP true y z σ
lemma at_compare_sub (y z:Tm S) (σ:SubEnv S):
    (O.at_compare L KY KP y z).subst σ = (O.subst σ).at_compare (L.subst σ) (KY.subst σ) (KP.subst σ) (y.subst σ) (z.subst σ):=
  O.featureSub L KY KP (.every true) y z σ
lemma at_ae_sub (y z:Tm S) (σ:SubEnv S):
    (O.at_ae L KY KP y z).subst σ = (O.subst σ).at_ae (L.subst σ) (KY.subst σ) (KP.subst σ) (y.subst σ) (z.subst σ):=
  O.featureSub L KY KP full y z σ
abbrev at_compareBody_ren (y z:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(O.at_compareBody_sub L KY KP y z (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
abbrev at_compare_ren (y z:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(O.at_compare_sub L KY KP y z (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
abbrev at_ae_ren (y z:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(O.at_ae_sub L KY KP y z (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
lemma at_compareBody_instantiate (y z i:Tm S):
    (O.at_compareBody L KY KP y z).instantiate i = L.iff (O.at_observe L KY KP i y) (O.at_observe L KY KP i z):=
  O.bodyOpen L KY KP true y z i
end
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {O:ObsC S}
    (H:O.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma at_observe_formula {i y:Tm S}
    (hi:Ty P Γ i (O.rel.chan.predTy O.rel.probe.car)) (mi:Moded γ i .data)
    (hy:Ty P Γ y O.car) (my:Moded γ y .data):
    L.Fml (O.at_observe L.code KY.code KP.code i y):=by
  have hp:=Q.typed H.rel KY KP hi mi
  exact H.copies_formed.observe_formula H.rel.probe.carSort H.rel.probe.carMode hy my hp.1 hp.2
variable {y z:Tm S}
lemma readFamily (b:Bool) (u:(Spine.Data P Γ γ) y O.car) (v:(Spine.Data P Γ γ) z O.car):L.Family (O.rel.binDom true) ((O.readBody L.code KY.code KP.code) b y z):=by
  intro Δ δ e i hi mi
  rw [bodyRen,bodyOpen]
  have test {x} (d:(Spine.Data P Γ γ) x O.car):=(H.rename e).at_observe_formula (KY.rename e) (KP.rename e)
    (by change Ty _ _ _ (Tm.rename _ (O.rel.chan.predTy O.rel.probe.car)) at hi
        simpa only [RelC.p_type_ren,ObsC.rename] using hi) mi (car_typed_ren (O:=O) e d.1) (e.moded d.2)
  cases b
  . exact test u
  . exact (L.rename e).iff_formula (test u) (test v)
lemma featureTyped (f) (u:(Spine.Data P Γ γ) y O.car) (v:(Spine.Data P Γ γ) z O.car):L.Fml (O.feature L.code KY.code KP.code y z f):=by
  induction f with
  | inner => exact L.iff_formula (H.bitInner_formula u.1 u.2) (H.bitInner_formula v.1 v.2)
  | outer => exact L.iff_formula (H.bitOuter_formula u.1 u.2) (H.bitOuter_formula v.1 v.2)
  | conj _ _ a b => exact L.conj_formula a b
  | every b =>
    obtain ⟨s,hs⟩:=KP.triple.domain.1
    exact L.all_formula_family KP (H.rel.binSorted true) (H.rel.binMode true)
      (H.rel.binSorted true s hs) (H.readFamily KY KP b u v)
variable (hy:Ty P Γ y O.car) (my:Moded γ y .data)
  (hz:Ty P Γ z O.car) (mz:Moded γ z .data)
include hy my
include hz mz
lemma at_compareBody_family:
    L.Family (O.rel.chan.predTy O.rel.probe.car) (O.at_compareBody L.code KY.code KP.code y z):=
  H.readFamily KY KP true ⟨hy,my⟩ ⟨hz,mz⟩
lemma at_compare_formula:
    L.Fml (O.at_compare L.code KY.code KP.code y z):=
  H.featureTyped KY KP (.every true) ⟨hy,my⟩ ⟨hz,mz⟩
lemma at_ae_formula:
    L.Fml (O.at_ae L.code KY.code KP.code y z):=
  H.featureTyped KY KP full ⟨hy,my⟩ ⟨hz,mz⟩
end Form
end ObsC
end
section
namespace SpecC.SF
universe u
variable {S:Type u} [ProbeSem S]
structure Frame (S:Type u) where
  b:SpecC S
  l:LogC S
  y:QuantC S
  k:QuantC S
  slot:SubEnv S
namespace Frame
variable (e:Frame S)
def sub (σ:SubEnv S):Frame S:=⟨e.b.subst σ,e.l.subst σ,e.y.subst σ,e.k.subst σ,fun j => (e.slot j).subst σ⟩
def ren (ρ:Nat -> Nat):Frame S:=⟨e.b.rename ρ,e.l.rename ρ,e.y.rename ρ,e.k.rename ρ,fun j => (e.slot j).rename ρ⟩
def push (a:Tm S):Frame S:={e with slot:=fun j => Nat.casesOn j a e.slot}
def bind:=(e.ren Nat.succ).push (.var 0)
lemma subPush (e:Frame S) (a:Tm S) (σ:SubEnv S):(e.push a).sub σ = (e.sub σ).push (a.subst σ):=by
  simp only [push,sub]; congr 1; funext j; cases j <;> rfl
lemma bindSub (σ:SubEnv S):e.bind.sub (Tm.liftSub σ) = (e.sub σ).bind:=by
  simp only [bind,push,ren,sub,sub_ren,ren_sub,LogC.sub_ren,LogC.ren_sub,QuantC.subst,QuantC.rename,PWrap.sub_ren,PWrap.ren_sub]; congr 1; funext j; cases j <;> simp [Tm.sub_ren,Tm.ren_sub,Tm.liftSub,Tm.subst] <;> rfl
lemma openSub (a:Tm S):e.bind.sub (Tm.single a) = e.push a:=by
  simp only [bind,push,ren,sub,instRaise,LogC.instRaise,QuantC.instRaise]; congr 1; funext j; cases j <;> simp [Tm.sub_lift_single,Tm.subst,Tm.single]
lemma varRen (ρ:Nat -> Nat):e.sub (Tm.var ∘ ρ) = e.ren ρ:=by
  have h:=PEnv.varRen (PEnv.mk e.b e.l e.y e.k (.var 0) (.var 0)) ρ
  simp only [PEnv.sub,PEnv.ren,PEnv.mk.injEq] at h
  simp only [sub,ren,h.1,h.2.1,h.2.2.1,h.2.2.2.1,Tm.sub_var_ren]
end Frame
structure Unary (S:Type u) where
  act:SpecC S -> LogC S -> QuantC S -> QuantC S -> Tm S -> Tm S
  sub (b l y k a σ):(act b l y k a).subst σ = act (b.subst σ) (l.subst σ) (y.subst σ) (k.subst σ) (a.subst σ)
structure Binary (S:Type u) where
  act:SpecC S -> LogC S -> QuantC S -> QuantC S -> Tm S -> Tm S -> Tm S
  sub (b l y k a c σ):(act b l y k a c).subst σ = act (b.subst σ) (l.subst σ) (y.subst σ) (k.subst σ) (a.subst σ) (c.subst σ)
inductive F (S:Type u):Nat -> Type u where
  | pairOp:Binary S -> F S n -> F S n -> F S n
  | op:Unary S -> F S n -> F S n
  | neg:F S n -> F S n
  | build:F S (n+1) -> F S n
  | letE:F S n -> F S (n+1) -> F S n
  | var:Fin n -> F S n
  | tag:Fin 3 -> F S n -> F S n
  | binary:Bool -> F S n -> F S n
  | ev:F S n -> F S n -> F S n
  | ae:F S n -> F S n -> F S n
  | le:F S n -> F S n -> F S n
  | test:F S n -> F S n -> F S n
  | baseCmp:F S n -> F S n -> F S n
  | act:F S n -> F S n
  | cmp:F S n -> F S n -> F S n
  | imp:F S n -> F S n -> F S n
  | iff:F S n -> F S n -> F S n
  | disj:F S n -> F S n -> F S n
  | basePred:F S (n+1) -> F S n
  | pred:F S (n+1) -> F S n
  | allY:F S (n+1) -> F S n
  | allX:F S (n+1) -> F S n
  | allP:F S (n+1) -> F S n
  | exX:F S (n+1) -> F S n
def interp (f:F S n) (e:Frame S):Tm S:=match f with
  | .pairOp k a c => k.act e.b e.l e.y e.k (interp a e) (interp c e)
  | .op k a => k.act e.b e.l e.y e.k (interp a e)
  | .neg a => e.l.neg (interp a e)
  | .build a => e.b.rel.logical.build e.b.rel.probe.car (interp a e.bind)
  | .letE a b => interp b (e.push (interp a e))
  | .var i => e.slot i
  | .tag t a => e.b.obs.tagged e.l t (interp a e)
  | .binary t a => e.b.rel.at_binary t e.l e.y e.k (interp a e)
  | .ev a b => e.b.ev (interp a e) (interp b e)
  | .ae a b => e.b.obs.at_ae e.l e.y e.k (interp a e) (interp b e)
  | .le a b => e.b.rel.at_le e.l e.y e.k (interp a e) (interp b e)
  | .test a b => e.b.rel.chan.eval e.b.rel.probe.car (interp a e) (interp b e)
  | .baseCmp a b => e.b.rel.chan.predCmp e.l e.y e.b.baseTy (interp a e) (interp b e)
  | .act a => ProbeSem.act e.b.rel e.l e.y e.k (interp a e)
  | .cmp a b => e.b.rel.chan.predCmp e.l e.y e.b.rel.probe.car (interp a e) (interp b e)
  | .imp a b => e.l.imp (interp a e) (interp b e)
  | .iff a b => e.l.iff (interp a e) (interp b e)
  | .disj a b => e.l.disj (interp a e) (interp b e)
  | .basePred a => e.b.rel.chan.pred e.b.baseTy (interp a e.bind)
  | .pred a => e.b.rel.chan.pred e.b.rel.probe.car (interp a e.bind)
  | .allY a => e.y.all e.b.yType (interp a e.bind)
  | .allX a => e.y.all e.b.xType (interp a e.bind)
  | .allP a => e.k.all e.b.xPredType (interp a e.bind)
  | .exX a => e.l.ex e.y e.b.xType (interp a e.bind)
lemma fusion (f:F S n) (e:Frame S) (σ:SubEnv S):(interp f e).subst σ = interp f (e.sub σ):=by
  induction f generalizing e σ <;> simp only [interp,Binary.sub,Unary.sub,ProbeSem.sub,LogC.neg_sub,DWrap.build_sub,DWrap.argSub,ite_true,Frame.subPush,ObsC.tagged_sub,RelC.at_binary_sub,ev_sub,ObsC.at_ae_sub,RelC.at_le_sub,ChanC.eval_sub,ChanC.predCmp_sub,LogC.imp_sub,LogC.iff_sub,LogC.disj_sub,ChanC.pred_sub,QuantC.all_sub,LogC.ex_sub,yType_sub,xType_sub,xPredType_sub,ProbeC.car_sub,baseTy_sub, *,Frame.bindSub] <;> rfl
lemma renLaw (f:F S n) (e:Frame S) (ρ:Nat -> Nat):(interp f e).rename ρ = interp f (e.ren ρ):=by rw [← Tm.sub_var_ren,fusion,Frame.varRen]
lemma opening (f:F S (n+1)) (e:Frame S) (a:Tm S):(interp f e.bind).instantiate a = interp f (e.push a):=by rw [Tm.instantiate,fusion,Frame.openSub]
lemma bodySub (f:F S (n+1)) (e:Frame S) (σ:SubEnv S):(interp f e.bind).subst (Tm.liftSub σ) = interp f (e.sub σ).bind:=by rw [fusion,Frame.bindSub]
lemma bodyRen (f:F S (n+1)) (e:Frame S) (ρ:Nat -> Nat):(interp f e.bind).rename (Tm.liftRen ρ) = interp f (e.ren ρ).bind:=by
  have h:Tm.liftSub ((@Tm.var S) ∘ ρ) = Tm.var ∘ Tm.liftRen ρ:=by funext j; cases j <;> rfl
  simpa only [h,Tm.sub_var_ren,Frame.varRen] using bodySub f e (Tm.var ∘ ρ)
def frame (B:SpecC S) (L:LogC S) (Y K:QuantC S):Ctx S -> Frame S
  | [] => ⟨B,L,Y,K,fun _ => B.type⟩
  | a :: as => (frame B L Y K as).push a
namespace Frame
lemma renPush (e:Frame S) (a:Tm S) (ρ:Nat -> Nat):(e.push a).ren ρ = (e.ren ρ).push (a.rename ρ):=by
  simp only [push,ren]; congr 1; funext j; cases j <;> rfl
end Frame
variable (B:SpecC S) (L:LogC S) (Y K:QuantC S) (xs:Ctx S)
lemma frameSub (σ:SubEnv S):(frame B L Y K xs).sub σ = frame (B.subst σ) (L.subst σ) (Y.subst σ) (K.subst σ) (xs.map (Tm.subst σ)):=by induction xs <;> simp only [frame,List.map_cons,List.map_nil,Frame.subPush, *] <;> rfl
lemma frameRen (ρ:Nat -> Nat):(frame B L Y K xs).ren ρ = frame (B.rename ρ) (L.rename ρ) (Y.rename ρ) (K.rename ρ) (xs.map (Tm.rename ρ)):=by induction xs <;> simp only [frame,List.map_cons,List.map_nil,Frame.renPush, *] <;> rfl
def eval (f:F S n):=interp f (frame B L Y K xs)
lemma evalSub (f:F S n) (σ:SubEnv S):(eval B L Y K xs f).subst σ = eval (B.subst σ) (L.subst σ) (Y.subst σ) (K.subst σ) (xs.map (Tm.subst σ)) f:=by simp only [eval,fusion,frameSub]
lemma evalRen (f:F S n) (ρ:Nat -> Nat):(eval B L Y K xs f).rename ρ = eval (B.rename ρ) (L.rename ρ) (Y.rename ρ) (K.rename ρ) (xs.map (Tm.rename ρ)) f:=by simp only [eval,renLaw,frameRen]
def body (f:F S (n+1)):=interp f (frame B L Y K xs).bind
lemma boundSub (f:F S (n+1)) (σ:SubEnv S):(body B L Y K xs f).subst (Tm.liftSub σ) = body (B.subst σ) (L.subst σ) (Y.subst σ) (K.subst σ) (xs.map (Tm.subst σ)) f:=by simp only [body,bodySub,frameSub]
lemma boundRen (f:F S (n+1)) (ρ:Nat -> Nat):(body B L Y K xs f).rename (Tm.liftRen ρ) = body (B.rename ρ) (L.rename ρ) (Y.rename ρ) (K.rename ρ) (xs.map (Tm.rename ρ)) f:=by simp only [body,bodyRen,frameRen]
lemma bodyOpen (f:F S (n+1)) (a:Tm S):(body B L Y K xs f).instantiate a = eval B L Y K (a :: xs) f:=opening f _ a
end SpecC.SF
end
section
namespace SpecC.SF
universe u
variable {S:Type u} [Q:ProbeSem S]
inductive K where | x | y | v | i | raw
def K.ty (B:SpecC S):K -> Tm S
  | .x => B.xType | .y => B.yType | .v => B.predType | .i => B.xPredType | .raw => B.rel.probe.car
structure World (S:Type u) where
  {P:Specification S}
  {Γ:Ctx S}
  {γ:Modes}
  {C:ProfileSet S}
  {I J k p n g j h:Set S}
  {B:SpecC S}
  {L:Setup P Γ γ C}
  H:B.Form L I J k p n g j h
  Y:L.Route j
  Z:L.Route h
variable (w:World S)
abbrev World.fr (a:SubEnv S):Frame S:=⟨w.B,w.L.code,w.Y.code,w.Z.code,a⟩
abbrev World.tm (k:K) (a:Tm S):=Ty w.P w.Γ a (k.ty w.B) /\ Moded w.γ a .data
def World.slots:List K -> (SubEnv S) -> Prop
  | [],_ => True
  | k::ks,a => w.tm k (a 0) /\ slots ks (a ∘ Nat.succ)
variable {w} {ks:List K} {a:SubEnv S}
abbrev World.future (e:Emb w.P w.Γ w.γ Δ δ):World S:=⟨w.H.rename e,w.Y.rename e,w.Z.rename e⟩
lemma tyRen (k:K) (B:SpecC S) (ρ:Nat -> Nat):(k.ty B).rename ρ = k.ty (B.rename ρ):=by
  cases k <;> simp only [K.ty,xType_ren,yType_ren,predType_ren,xPredType_ren,ProbeC.car_ren] <;> rfl
lemma slotsRen (e:Emb w.P w.Γ w.γ Δ δ) (d:w.slots ks a):
    (w.future e).slots ks (fun i => (a i).rename e.idx):=by
  induction ks generalizing a with
  | nil => trivial
  | cons k ks ih => exact ⟨⟨tyRen k w.B e.idx ▸ e.typing d.1.1,e.moded d.1.2⟩,ih d.2⟩
abbrev TermJdg (ks:List K) (f:F S ks.length) (k:K):=∀ (w:World S) {a},w.slots ks a -> w.tm k (interp f (w.fr a))
abbrev Fm (ks:List K) (f:F S ks.length):=∀ (w:World S) {a},w.slots ks a -> w.L.Fml (interp f (w.fr a))
variable {k l:K} {f g:F S ks.length}
lemma v0:TermJdg (k::ks) (.var 0:F S _) k:=fun _ _ d => d.1
lemma v1:TermJdg (l::k::ks) (.var 1:F S _) k:=fun _ _ d => d.2.1
lemma v2:TermJdg (t::l::k::ks) (.var 2:F S _) k:=fun _ _ d => d.2.2.1
lemma family {b:F S (ks.length+1)} (db:Fm (k::ks) b) (w:World S) (d:w.slots ks a):
    w.L.Family (k.ty w.B) (interp b (w.fr a).bind):=by
  intro Δ δ e x hx mx
  rw [bodyRen,opening]
  exact db (w.future e) ⟨⟨tyRen k w.B e.idx ▸ hx,mx⟩,slotsRen e d⟩
lemma simp (df:Fm ks f) (dg:Fm ks g):Fm ks (.imp f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.L.imp_formula hf hg
lemma siff (df:Fm ks f) (dg:Fm ks g):Fm ks (.iff f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.L.iff_formula hf hg
lemma sdisj (df:Fm ks f) (dg:Fm ks g):Fm ks (.disj f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.L.disj_formula hf hg
lemma sneg (df:Fm ks f):Fm ks (.neg f):=by
  intro w a d
  have hf:=df w d
  exact w.L.neg_formula hf
lemma stag (t:Fin 3) (df:TermJdg ks f .x):TermJdg ks (.tag t f) .y:=by
  intro w a d
  have hf:=df w d
  exact w.H.tagged_typed t hf.1 hf.2
lemma sev (df:TermJdg ks f .v) (dg:TermJdg ks g .y):Fm ks (.ev f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.H.ev_formula hf.1 hf.2 hg.1 hg.2
lemma sae (df:TermJdg ks f .y) (dg:TermJdg ks g .y):Fm ks (.ae f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.H.obs.at_ae_formula w.Y w.Z hf.1 hf.2 hg.1 hg.2
lemma sle (df:TermJdg ks f .i) (dg:TermJdg ks g .x):Fm ks (.le f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.H.relFormed.at_le_formula w.Y w.Z hf.1 hf.2 hg.1 hg.2
lemma stest (df:TermJdg ks f .i) (dg:TermJdg ks g .x):Fm ks (.test f g):=by
  intro w a d
  have hf:=df w d
  have hg:=dg w d
  exact w.H.relFormed.chan.eval_formula w.H.relFormed.probe.carSort w.H.relFormed.probe.carMode hf.1 hf.2 hg.1 hg.2
lemma sbinaryT (df:TermJdg ks f .x):Fm ks (.binary true f):=by
  intro w a d
  have hf:=df w d
  exact w.H.relFormed.at_binary_formula w.Y w.Z true hf.1 hf.2
lemma sbinaryF (df:TermJdg ks f .i):Fm ks (.binary false f):=by
  intro w a d
  have hf:=df w d
  exact w.H.relFormed.at_binary_formula w.Y w.Z false hf.1 hf.2
lemma sact (df:TermJdg ks f .i):TermJdg ks (.act f) .raw:=by
  intro w a d
  have hf:=df w d
  exact Q.typed w.H.relFormed w.Y w.Z hf.1 hf.2
variable {b:F S (ks.length+1)}
lemma sallX (db:Fm (.x::ks) b):Fm ks (.allX b):=by
  intro w a d
  obtain ⟨s,hs⟩:=w.Y.triple.domain.1
  exact w.L.all_formula_family w.Y w.H.x_sorted w.H.x_mode (w.H.x_sorted s hs) (family db w d)
lemma sallY (db:Fm (.y::ks) b):Fm ks (.allY b):=by
  intro w a d
  obtain ⟨s,hs⟩:=w.Y.triple.domain.1
  exact w.L.all_formula_family w.Y w.H.y_sorted w.H.y_mode (w.H.y_sorted s hs) (family db w d)
lemma sexX (db:Fm (.x::ks) b):Fm ks (.exX b):=fun w _ d => w.L.ex_formula w.Y w.H.x_sorted w.H.x_mode (family db w d)
lemma sallP (db:Fm (.i::ks) b):Fm ks (.allP b):=by
  intro w a d
  obtain ⟨s,hs⟩:=w.Z.triple.domain.1
  have h:=w.H.relFormed
  exact w.L.all_formula_family w.Z (h.chan.predicate_sorted h.probe.carSort) (h.chan.predicate_mode h.probe.carMode) (h.chan.predicate_sorted h.probe.carSort s hs) (family db w d)
lemma spred (db:Fm (.x::ks) b):TermJdg ks (.pred b) .i:=by
  intro w a d
  have h:=w.H.relFormed
  obtain ⟨s,hs⟩:=h.probe.funTriple.domain.1
  exact h.chan.pred_typed h.probe.carSort h.probe.carMode (family db w d) (h.probe.raw.sorted h.probe.carSort s hs)
lemma slet (df:TermJdg ks f k) (db:Fm (k::ks) b):Fm ks (.letE f b):=fun w _ d => db w ⟨df w d,d⟩
abbrev World.args (w:World S) (xs:Ctx S):=(frame w.B w.L.code w.Y.code w.Z.code xs).slot
abbrev B0 {t:K} {f:F S 1} (d:Fm (t::[]) f) (w:World S):w.L.Family (t.ty w.B) (body w.B w.L.code w.Y.code w.Z.code [] f):=
  family d w (a:=w.args []) trivial
abbrev T0 {t:K} {f:F S 0} (d:TermJdg [] f t) (w:World S):w.tm t (eval w.B w.L.code w.Y.code w.Z.code [] f):=
  d w (a:=w.args []) trivial
abbrev F1 {k:K} {f:F S 1} (d:Fm [k] f) (w:World S) { x:Tm S} (hx:Ty w.P w.Γ x (k.ty w.B)) (mx:Moded w.γ x .data):w.L.Fml (eval w.B w.L.code w.Y.code w.Z.code [x] f):=
  d w (a:=w.args [x]) ⟨⟨hx,mx⟩,trivial⟩
abbrev B1 {k t:K} {f:F S 2} (d:Fm (t::[k]) f) (w:World S) { x:Tm S} (hx:Ty w.P w.Γ x (k.ty w.B)) (mx:Moded w.γ x .data):w.L.Family (t.ty w.B) (body w.B w.L.code w.Y.code w.Z.code [x] f):=
  family d w (a:=w.args [x]) ⟨⟨hx,mx⟩,trivial⟩
abbrev T1 {k t:K} {f:F S 1} (d:TermJdg [k] f t) (w:World S) { x:Tm S} (hx:Ty w.P w.Γ x (k.ty w.B)) (mx:Moded w.γ x .data):w.tm t (eval w.B w.L.code w.Y.code w.Z.code [x] f):=
  d w (a:=w.args [x]) ⟨⟨hx,mx⟩,trivial⟩
abbrev F2 {k l:K} {f:F S 2} (d:Fm [l,k] f) (w:World S) { x:Tm S} (hx:Ty w.P w.Γ x (k.ty w.B)) (mx:Moded w.γ x .data) { y:Tm S} (hy:Ty w.P w.Γ y (l.ty w.B)) (my:Moded w.γ y .data):w.L.Fml (eval w.B w.L.code w.Y.code w.Z.code [y,x] f):=
  d w (a:=w.args [y,x]) ⟨⟨hy,my⟩,⟨hx,mx⟩,trivial⟩
omit Q in
lemma frameArgs (w:World S) (a:Ctx S):frame w.B w.L.code w.Y.code w.Z.code a = w.fr (w.args a):=by
  induction a with
  | nil => rfl
  | cons x xs ih => change (frame _ _ _ _ xs).push x = _; rw [ih]; rfl
lemma readPred {ks:List K} {b:F S (ks.length+1)} (db:Fm (.x::ks) b) (w:World S)
    {xs x} (d:w.slots ks (w.args xs)) (dx:w.tm .x x):
    let r:=w.B.rel
    EquivF w.P w.Γ w.γ (r.chan.eval r.probe.car (eval w.B w.L.code w.Y.code w.Z.code xs (.pred b)) x)
      (eval w.B w.L.code w.Y.code w.Z.code (r.chan.round r.probe.car x :: xs) b):=by
  let r:=w.H.relFormed
  obtain ⟨s,hs⟩:=r.probe.funTriple.domain.1
  have he:=r.chan.pred_evaluation r.probe.carSort r.probe.carMode (family db w d)
    (r.probe.raw.sorted r.probe.carSort s hs) dx.1 dx.2
  rw [← frameArgs] at he
  change EquivF _ _ _ _ ((body w.B w.L.code w.Y.code w.Z.code xs b).instantiate _) at he
  rw [bodyOpen] at he
  unfold eval at *
  simp only [frameArgs] at *
  exact he
end SpecC.SF
end
section
namespace SpecC.SF
universe u
variable {S:Type u} [ProbeSem S]
abbrev Judg (S:Type u):=Specification S -> Ctx S -> (Modes) -> Frame S -> Prop
abbrev atomJ (f:F S n):Judg S:=fun P Γ γ t => Prov P Γ γ (interp f t)
abbrev arrJ (f:F S n) (J:Judg S):Judg S:=fun P Γ γ t => atomJ f P Γ γ t -> J P Γ γ t
abbrev piJ (k:K) (J:Judg S):Judg S:=fun P Γ γ t => ∀ x,Ty P Γ x (k.ty t.b) -> Moded γ x .data -> J P Γ γ (t.push x)
abbrev FutureJ (J:Judg S) (w:World S) (t:Frame S):=∀ Δ δ (e:Emb w.P w.Γ w.γ Δ δ),J w.P Δ δ (t.ren e.idx)
structure Clause (ks:List K) (f:F S ks.length) (J:Judg S):Prop where
  formed:Fm ks f
  use:∀ (w:World S) {a},w.slots ks a -> atomJ f w.P w.Γ w.γ (w.fr a) -> J w.P w.Γ w.γ (w.fr a)
  build:∀ (w:World S) {a},w.slots ks a -> FutureJ J w (w.fr a) -> atomJ f w.P w.Γ w.γ (w.fr a)
variable {ks:List K} {f g:F S ks.length} {J:Judg S}
lemma adequate (c:Clause ks f J) (w:World S) (d:w.slots ks a):atomJ f w.P w.Γ w.γ (w.fr a) ↔ FutureJ J w (w.fr a):=by
  refine ⟨?_,c.build w d⟩
  intro h Δ δ e
  apply c.use (w.future e) (slotsRen e d)
  change Prov _ _ _ (interp f ((w.fr a).ren e.idx))
  rw [← renLaw]; exact h.rename e
lemma catom (df:Fm ks f):Clause ks f (atomJ f):=by
  refine ⟨df,fun _ _ _ h => h,?_⟩
  intro w a d h
  obtain ⟨s,hs⟩:=w.Y.triple.domain.1
  have z:=h _ _ (Emb.refl (w.H.x_sorted s hs).valid _)
  simpa only [atomJ,← renLaw,Emb.refl,Tm.ren_id] using z
omit [ProbeSem S] in
lemma renComp (t:Frame S) (r s:Nat -> Nat):(t.ren r).ren s = t.ren (s ∘ r):=by
  simp only [Frame.ren,SpecC.ren_comp,LogC.ren_comp,QuantC.ren_comp,Tm.ren_comp]
lemma cone (c:Clause ks f J) (w:World S) (d:w.slots ks a) {Δ δ} (e:Emb w.P w.Γ w.γ Δ δ):
    Prov w.P Δ δ ((interp f (w.fr a)).rename e.idx) ↔
      ∀ Θ θ (q:Emb w.P Δ δ Θ θ),J w.P Θ θ ((w.fr a).ren (e.comp q).idx):=by
  rw [renLaw]
  refine (adequate c (w.future e) (slotsRen e d)).trans ?_
  apply forall_congr'; intro Θ; apply forall_congr'; intro θ; apply forall_congr'; intro q
  change J _ _ _ (((w.fr a).ren e.idx).ren q.idx) ↔ _
  rw [renComp]; rfl
lemma carr (df:Fm ks f) (c:Clause ks g J):Clause ks (.imp f g) (arrJ f J):=by
  refine ⟨SF.simp df c.formed,?_,?_⟩
  . intro w a d h p
    exact c.use w d (w.L.imp_elim (df w d) (c.formed w d) h p)
  . intro w a d h
    apply w.L.imp_intro_future (df w d) (c.formed w d)
    intro Δ δ e p
    rw [renLaw]
    apply c.build (w.future e) (slotsRen e d)
    intro Θ θ q
    change J _ _ _ (((w.fr a).ren e.idx).ren q.idx)
    rw [renComp]
    apply h _ _ (e.comp q)
    change Prov _ _ _ (interp f ((w.fr a).ren (q.idx ∘ e.idx)))
    rw [← renLaw,← Tm.ren_comp]; exact p.rename q
lemma cX {b:F S (ks.length+1)} (c:Clause (.x::ks) b J):Clause ks (.allX b) (piJ .x J):=by
  refine ⟨sallX c.formed,?_,?_⟩
  . intro w a d h x hx mx
    obtain ⟨s,hs⟩:=w.Y.triple.domain.1
    apply c.use w (a:=((w.fr a).push x).slot) ⟨⟨hx,mx⟩,d⟩
    have z:=w.L.all_elim_family w.Y w.H.x_sorted w.H.x_mode (w.H.x_sorted s hs) (family c.formed w d) hx mx h
    change Prov _ _ _ (interp b ((w.fr a).push x))
    rw [← opening]; exact z
  . intro w a d h
    obtain ⟨s,hs⟩:=w.Y.triple.domain.1
    apply w.L.all_intro_future w.Y w.H.x_sorted w.H.x_mode (w.H.x_sorted s hs) (family c.formed w d)
    intro Δ δ e x hx mx
    rw [bodyRen,opening]
    let t:=(w.fr a).ren e.idx
    have dx:(w.future e).tm .x x:=⟨tyRen .x w.B e.idx ▸ hx,mx⟩
    apply c.build (w.future e) (a:=(t.push x).slot) ⟨dx,slotsRen e d⟩
    intro Θ θ q
    change J _ _ _ ((t.push x).ren q.idx)
    rw [Frame.renPush]; dsimp only [t]; rw [renComp]
    apply h _ _ (e.comp q) _ _ (q.moded mx)
    change Ty _ _ _ (K.x.ty (w.B.rename (q.idx ∘ e.idx)))
    rw [← tyRen,← Tm.ren_comp]; exact q.typing hx
lemma cP {b:F S (ks.length+1)} (c:Clause (.i::ks) b J):Clause ks (.allP b) (piJ .i J):=by
  refine ⟨sallP c.formed,?_,?_⟩
  . intro w a d h x hx mx
    obtain ⟨s,hs⟩:=w.Z.triple.domain.1
    apply c.use w (a:=((w.fr a).push x).slot) ⟨⟨hx,mx⟩,d⟩
    have z:=w.L.all_elim_family w.Z (w.H.relFormed.chan.predicate_sorted w.H.relFormed.probe.carSort) (w.H.relFormed.chan.predicate_mode w.H.relFormed.probe.carMode) ((w.H.relFormed.chan.predicate_sorted w.H.relFormed.probe.carSort) s hs) (family c.formed w d) hx mx h
    change Prov _ _ _ (interp b ((w.fr a).push x))
    rw [← opening]; exact z
  . intro w a d h
    obtain ⟨s,hs⟩:=w.Z.triple.domain.1
    apply w.L.all_intro_future w.Z (w.H.relFormed.chan.predicate_sorted w.H.relFormed.probe.carSort) (w.H.relFormed.chan.predicate_mode w.H.relFormed.probe.carMode) ((w.H.relFormed.chan.predicate_sorted w.H.relFormed.probe.carSort) s hs) (family c.formed w d)
    intro Δ δ e x hx mx
    rw [bodyRen,opening]
    let t:=(w.fr a).ren e.idx
    have dx:(w.future e).tm .i x:=⟨tyRen .i w.B e.idx ▸ hx,mx⟩
    apply c.build (w.future e) (a:=(t.push x).slot) ⟨dx,slotsRen e d⟩
    intro Θ θ q
    change J _ _ _ ((t.push x).ren q.idx)
    rw [Frame.renPush]; dsimp only [t]; rw [renComp]
    apply h _ _ (e.comp q) _ _ (q.moded mx)
    change Ty _ _ _ (K.i.ty (w.B.rename (q.idx ∘ e.idx)))
    rw [← tyRen,← Tm.ren_comp]; exact q.typing hx
abbrev one {f:F S 1} (c:Clause [k] f J) (w:World S) {x} (hx:w.tm k x):=
  adequate c w (a:=w.args [x]) ⟨hx,trivial⟩
abbrev useOne {f:F S 1} (c:Clause [k] f J) (w:World S) {x} (hx:w.tm k x):=
  c.use w (a:=w.args [x]) ⟨hx,trivial⟩
end SpecC.SF
end
section
namespace SpecC.SF
universe u
variable {S:Type u} [ProbeSem S] {ks:List K} {f:F S ks.length} {J:Judg S}
lemma clauseCongr (c:Clause ks f J) (w:World S) {a b:SubEnv S}
    (da:w.slots ks a) (db:w.slots ks b)
    (h:∀ Δ δ (e:Emb w.P w.Γ w.γ Δ δ),J w.P Δ δ ((w.fr a).ren e.idx) ↔ J w.P Δ δ ((w.fr b).ren e.idx)):
    EquivF w.P w.Γ w.γ (interp f (w.fr a)) (interp f (w.fr b)):=by
  have eqv {Δ δ} (e:Emb w.P w.Γ w.γ Δ δ):=by
    exact (cone c w da e).trans ((forall_congr' fun Θ => forall_congr' fun θ => forall_congr' fun q => h Θ θ (e.comp q)).trans (cone c w db e).symm)
  exact (c.formed w da).equivalent_of_future (c.formed w db) (fun _ _ e => (eqv e).mp) (fun _ _ e => (eqv e).mpr)
lemma represent {ks:List K} {f:F S ks.length} {J:Judg S}
    (c:Clause ks f J) (w:World S) {a} (d:w.slots ks a) {r} (fr:w.L.Fml r)
    (h:∀ Δ δ (e:Emb w.P w.Γ w.γ Δ δ),
      J w.P Δ δ ((w.fr a).ren e.idx) ↔ Prov w.P Δ δ (r.rename e.idx)):
    EquivF w.P w.Γ w.γ (interp f (w.fr a)) r:=by
  apply (c.formed w d).equivalent_of_future fr
  . intro Δ δ e p
    rw [renLaw] at p
    exact (h _ _ e).1 (c.use (w.future e) (slotsRen e d) p)
  . intro Δ δ e p
    apply (cone c w d e).2
    intro Θ θ q
    apply (h _ _ (e.comp q)).2
    simpa only [Emb.comp,Tm.ren_comp] using p.rename q
end SpecC.SF
end
section
namespace RelC
universe u
variable {S:Type u} {P:Specification S}
variable [Q:ProbeSem S]
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma gen_xCompare_round {x:Tm S}
    (hx:Ty P Γ x (R.chan.logTy R.probe.car)) (mx:Moded γ x .data):
    Prov P Γ γ (R.at_xCompare L.code KY.code KP.code x (R.chan.round R.probe.car x)):=by
  have hr:=H.chan.round_typed H.probe.carSort H.probe.carMode hx mx
  apply H.at_xCompare_intro KY KP hx mx hr.1 hr.2
  intro Δ δ e i hi mi
  have hv:=Q.typed (H.rename e) (KY.rename e) (KP.rename e) hi mi
  have hh:=(H.rename e).chan.primitive_round (H.rename e).probe.carSort
    (H.rename e).probe.carMode (x_typed_ren (R:=R) e hx) (e.moded mx) hv.1 hv.2
  simpa only [at_le,ChanC.round_ren,ProbeC.car_ren,chan_ren,
    Setup.code_ren,QRoute.code,QRoute.rename,QuantC.rename,
    RelC.rename,RelC.chan,ChanC.rename,ProbeC.rename] using hh.symm
end Form
end RelC
end
section
namespace SpecC.SF
variable {S:Type u} [ProbeSem S] {ks:List K} {b:F S (ks.length+1)}
variable (db:Fm (.x::ks) b) (w:World S) {xs:Ctx S}
abbrev Stable (w:World S) (xs:Ctx S) (b:F S (ks.length+1)):=∀ {x y},w.tm .x x -> w.tm .x y ->
    Prov w.P w.Γ w.γ (w.B.rel.at_xCompare w.L.code w.Y.code w.Z.code x y) ->
    EquivF w.P w.Γ w.γ (eval w.B w.L.code w.Y.code w.Z.code (x::xs) b) (eval w.B w.L.code w.Y.code w.Z.code (y::xs) b)
include db in
lemma descend (d:w.slots ks (w.args xs)) (s:Stable (ks:=ks) w xs b) {x} (hx:w.tm .x x):
    (EquivF w.P w.Γ w.γ) ((w.B.rel.chan.eval w.B.rel.probe.car ((eval w.B w.L.code w.Y.code w.Z.code) xs (F.pred b))) x) ((eval w.B w.L.code w.Y.code w.Z.code) (x::xs) b) /\ ∀ {y},w.tm .x y -> Prov w.P w.Γ w.γ
      (w.B.rel.at_xCompare w.L.code w.Y.code w.Z.code x y) -> (EquivF w.P w.Γ w.γ) ((w.B.rel.chan.eval w.B.rel.probe.car ((eval w.B w.L.code w.Y.code w.Z.code) xs (F.pred b))) x) ((w.B.rel.chan.eval w.B.rel.probe.car ((eval w.B w.L.code w.Y.code w.Z.code) xs (F.pred b))) y):=by
  let r:=w.H.relFormed
  have beta {a} (ha:w.tm .x a):=(readPred db w d ha).trans
    (s ha (r.chan.round_typed r.probe.carSort r.probe.carMode ha.1 ha.2) (r.gen_xCompare_round w.Y w.Z ha.1 ha.2)).symm
  exact ⟨beta hx,fun hy e => (beta hx).trans ((s hx hy e).trans (beta hy).symm)⟩
include db in
lemma descendExt (d:w.slots ks (w.args xs)) (s:∀ Δ δ (e:Emb w.P w.Γ w.γ Δ δ),
    Stable (ks:=ks) (w.future e) (xs.map (Tm.rename e.idx)) b):
    Prov w.P w.Γ w.γ (w.B.rel.at_extensional w.L.code w.Y.code w.Z.code ((eval w.B w.L.code w.Y.code w.Z.code) xs (F.pred b))):=by
  have ht:=spred db w d
  rw [← frameArgs] at ht
  apply w.H.relFormed.write₂ w.Y w.Z false ht
  intro Δ δ e x y hx hy _ he
  change EquivF _ _ _ ((w.B.rename e.idx).rel.chan.eval _ (((eval w.B w.L.code w.Y.code w.Z.code) xs (F.pred b)).rename e.idx) x) ((w.B.rename e.idx).rel.chan.eval _ (((eval w.B w.L.code w.Y.code w.Z.code) xs (F.pred b)).rename e.idx) y)
  simp only [evalRen]
  apply (descend db (w.future e) _ (s _ _ e) hx).2 hy he
  have eq:(fun i => (w.args xs i).rename e.idx) = (w.future e).args (xs.map (Tm.rename e.idx)):=congrArg Frame.slot (frameRen w.B w.L.code w.Y.code w.Z.code xs e.idx)
  rw [← eq]
  exact slotsRen e d
end SpecC.SF
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace SpecC
variable (B:SpecC S)
namespace SF
def member (pair:Bool) (i:Fin 3) (x w:F S n):F S n:=
  let atTag:=fun j => F.ae w (.tag j x)
  if pair then .disj (atTag 0) (atTag i) else atTag i
def supportStep:Support -> F S 3
  | .invariant => .imp (.ae (.var 1) (.var 0)) (.iff (.ev (.var 2) (.var 1)) (.ev (.var 2) (.var 0)))
  | .tagged pair i => .iff (.ev (.var 2) (.var 0)) (member pair i (.var 1) (.var 0))
def supportAt (t:Support):F S 2:=.allY (supportStep t)
def support (t:Support):F S 1:=match t with
  | .invariant => .allY (supportAt t)
  | .tagged .. => .exX (supportAt t)
def testR (i:Fin (n+1)):F S (n+1):=.ev (.var i) (.tag 1 (.var 0))
def rStep:F S 2:=.imp (.binary true (.var 0)) (.imp (.ev (.var 1) (.tag 2 (.var 0))) (.le (.pred (testR 2)) (.var 0)))
def propertyR:F S 1:=.imp (.binary false (.pred (testR 1))) (.allX rStep)
def property (t:Fin 7):F S 1:=match t.val with
  | 0 => support .invariant
  | 1 => support (.tagged false 0)
  | 2 => support (.tagged false 1)
  | 3 => support (.tagged false 2)
  | 4 => support (.tagged true 1)
  | 5 => support (.tagged true 2)
  | _ => propertyR
def witness:Support -> K | .invariant => .y | .tagged .. => .x
lemma smember (p:Bool) (i:Fin 3) (dx:TermJdg ks x .x) (dw:TermJdg ks w .y):Fm ks (member p i x w:F S _):=by
  cases p
  . exact sae dw (stag i dx)
  . exact sdisj (sae dw (stag 0 dx)) (sae dw (stag i dx))
lemma sstep (t:Support):Fm [.y,witness t,.v] (supportStep t:F S _):=by
  cases t with
  | invariant => exact simp (sae v1 v0) (siff (sev v2 v1) (sev v2 v0))
  | tagged p i => exact siff (sev v2 v0) (smember p i v1 v0)
lemma sat (t:Support):Fm [witness t,.v] (supportAt t:F S _):=sallY (sstep t)
lemma ssupport (t:Support):Fm [.v] (support t:F S _):=by
  cases t with
  | invariant => exact sallY (sat .invariant)
  | tagged p i => exact sexX (sat (.tagged p i))
lemma srTest:Fm [.x,.v] (testR 1:F S _):=sev v1 (stag 1 v0)
lemma srStep:Fm [.x,.v] (rStep:F S _):=simp (sbinaryT v0) (simp (sev v1 (stag 2 v0)) (sle (spred (sev v2 (stag 1 v0))) v0))
lemma sr:Fm [.v] (propertyR:F S _):=simp (sbinaryF (spred srTest)) (sallX srStep)
lemma sproperty (i:Fin 7):Fm [.v] (property i:F S _):=by
  fin_cases i
  . exact ssupport .invariant
  . exact ssupport (.tagged false 0)
  . exact ssupport (.tagged false 1)
  . exact ssupport (.tagged false 2)
  . exact ssupport (.tagged true 1)
  . exact ssupport (.tagged true 2)
  . exact sr
abbrev OpenView (w:World S) (k:K) (f:F S (n+1)) (a b:Ctx S):=
  ∀ Δ δ (e:Emb w.P w.Γ w.γ Δ δ) x,(w.future e).tm k x ->
    let u:=w.future e
    let read:=fun xs:Ctx S => eval u.B u.L.code u.Y.code u.Z.code (x :: xs.map (Tm.rename e.idx)) f
    EquivF w.P Δ δ (read a) (read b)
def close (t:Support) (f:F S (n+1)):F S n:=match t with
  | .invariant => .allY f
  | .tagged .. => .exX f
lemma closeView {ks:List K} (t:Support) {f:F S (ks.length+1)} (df:Fm (witness t :: ks) f)
    (w:World S) {a b} (ha:w.slots ks (w.args a)) (hb:w.slots ks (w.args b)) (step:OpenView w (witness t) f a b):
    EquivF w.P w.Γ w.γ (eval w.B w.L.code w.Y.code w.Z.code a (close t f)) (eval w.B w.L.code w.Y.code w.Z.code b (close t f)):=by
  unfold eval; rw [frameArgs,frameArgs]
  cases t <;> first
    | apply w.L.all_equivalent_future w.Y w.H.y_sorted w.H.y_mode (family df w ha) (family df w hb)
    | apply w.L.ex_equivalent_future w.Y w.H.x_sorted w.H.x_mode (family df w ha) (family df w hb)
  all_goals
    intro Δ δ e x hx mx
    have z:=step Δ δ e x ⟨by first | exact tyRen .y w.B e.idx ▸ hx | exact tyRen .x w.B e.idx ▸ hx,mx⟩
    rw [← frameArgs,← frameArgs]
    change EquivF _ _ _ (((body _ _ _ _ a f).rename _).instantiate _) (((body _ _ _ _ b f).rename _).instantiate _)
    simpa only [boundRen,bodyOpen] using! z
open Form
structure Compared (w:World S) (v c:Tm S):Prop where
  left:w.tm .v v
  right:w.tm .v c
  cmp:Prov w.P w.Γ w.γ (w.B.rel.chan.predCmp w.L.code w.Y.code w.B.baseTy v c)
omit Q in
lemma Compared.future {w:World S} {v c} (h:Compared w v c) (e:Emb w.P w.Γ w.γ Δ δ):
    Compared (w.future e) (v.rename e.idx) (c.rename e.idx):=
  ⟨⟨v_typed_ren (B:=w.B) e h.left.1,e.moded h.left.2⟩,⟨v_typed_ren (B:=w.B) e h.right.1,e.moded h.right.2⟩,comparison_ren (B:=w.B) w.Y e h.cmp⟩
omit Q in
lemma Compared.read {w:World S} {v c x} (h:Compared w v c) (hx:w.tm .y x):EquivF w.P w.Γ w.γ (w.B.ev v x) (w.B.ev c x):=
  w.H.ev_compare w.Y h.left.1 h.left.2 h.right.1 h.right.2 hx.1 hx.2 h.cmp
lemma stepView (t:Support) (w:World S) {v c x y} (h:Compared w v c) (hx:w.tm (witness t) x) (hy:w.tm .y y):
    EquivF w.P w.Γ w.γ (eval w.B w.L.code w.Y.code w.Z.code [y,x,v] (supportStep t)) (eval w.B w.L.code w.Y.code w.Z.code [y,x,c] (supportStep t)):=by
  have form {v z} (hv:w.tm .v v) (hz:w.tm .y z):=w.H.ev_formula hv.1 hv.2 hz.1 hz.2
  cases t with
  | invariant =>
    have fa:=w.H.obs.at_ae_formula w.Y w.Z hx.1 hx.2 hy.1 hy.2
    exact w.L.imp_equivalent fa fa (w.L.iff_formula (form h.left hx) (form h.left hy)) (w.L.iff_formula (form h.right hx) (form h.right hy)) fa.equivalent_refl
      (w.L.iff_equivalent (form h.left hx) (form h.right hx) (form h.left hy) (form h.right hy) (h.read hx) (h.read hy))
  | tagged p i =>
    have fa:=F2 (smember p i v1 v0) w hx.1 hx.2 hy.1 hy.2
    cases p <;> exact w.L.iff_equivalent (form h.left hy) (form h.right hy) fa fa (h.read hy) fa.equivalent_refl
lemma rowView (t:Support) (w:World S) {v c x} (h:Compared w v c) (hx:w.tm (witness t) x):
    EquivF w.P w.Γ w.γ (eval w.B w.L.code w.Y.code w.Z.code [x,v] (supportAt t)) (eval w.B w.L.code w.Y.code w.Z.code [x,c] (supportAt t)):=by
  apply closeView .invariant (sstep t) w (a:=[x,v]) (b:=[x,c]) ⟨hx,h.left,trivial⟩ ⟨hx,h.right,trivial⟩
  intro Δ δ e y hy
  exact stepView t (w.future e) (h.future e) ⟨tyRen (witness t) w.B e.idx ▸ e.typing hx.1,e.moded hx.2⟩ hy
lemma supportView (t:Support) (w:World S) {v c} (h:Compared w v c):
    EquivF w.P w.Γ w.γ (eval w.B w.L.code w.Y.code w.Z.code [v] (support t)) (eval w.B w.L.code w.Y.code w.Z.code [c] (support t)):=by
  have view:=closeView t (sat t) w (a:=[v]) (b:=[c]) ⟨h.left,trivial⟩ ⟨h.right,trivial⟩ (fun _ _ e x hx => rowView t (w.future e) (h.future e) hx)
  cases t <;> exact view
end SF
def at_supportProperty (L:LogC S) (KY KP:QuantC S) (t:Support) (v:Tm S):=SF.eval B L KY KP [v] (SF.support t)
def at_propertyG (L:LogC S) (KY KP:QuantC S) (v:Tm S):=B.at_supportProperty L KY KP .invariant v
def at_propertyR (L:LogC S) (KY KP:QuantC S) (v:Tm S):=SF.eval B L KY KP [v] SF.propertyR
lemma rPred_interp (L:LogC S) (Y K:QuantC S) (v:Tm S):B.rPred L Y K v = SF.eval B L Y K [v] (.pred (SF.testR (1:Fin 2))):=rfl
def at_property (L:LogC S) (KY KP:QuantC S) (t:Fin 7) (v:Tm S):=SF.eval B L KY KP [v] (SF.property t)
def at_propertyBody (L:LogC S) (KY KP:QuantC S) (t:Fin 7):=SF.body B L KY KP [] (SF.property t)
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
include Q
open SF
abbrev at_rPred_typed:=@T1 _ _ _ _ _ (spred srTest) ((World.mk H KY KP))
abbrev at_propertyR_formula:=@F1 _ _ _ _ sr ((World.mk H KY KP))
abbrev at_propertyBody_family (t:Fin 7):=@B0 _ _ _ _ (sproperty t) ((World.mk H KY KP))
lemma at_rPred_evaluation {v x:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    EquivF P Γ γ (B.rel.chan.eval B.rel.probe.car (B.rPred L.code KY.code KP.code v) x)
      (B.rPredStep L.code KY.code KP.code v (B.rel.chan.round B.rel.probe.car x)):=readPred srTest ((World.mk H KY KP)) (xs:=[v]) ⟨⟨hv,mv⟩,trivial⟩ ⟨hx,mx⟩
namespace Tagged
variable {v c:Tm S}
omit H Q in
def Here (B:SpecC S) (l:LogC S) (P:Specification S) (Γ:Ctx S) (γ:Modes) (v c:Tm S):=∀ t:Fin 3,t ≠ 0 -> ∀ x,Ty P Γ x B.xType -> Moded γ x .data -> EquivF P Γ γ (B.ev v (B.obs.tagged l t x)) (B.ev c (B.obs.tagged l t x))
omit H Q in
def Agree (B:SpecC S) (l:LogC S) (P:Specification S) (Γ:Ctx S) (γ:Modes) (v c:Tm S):=Here B l P Γ γ v c /\ ∀ Δ δ (e:Emb P Γ γ Δ δ) (t:Fin 3),t ≠ 0 -> ∀ x,Ty P Δ x (B.rename e.idx).xType -> Moded δ x .data -> EquivF P Δ δ ((B.rename e.idx).ev (v.rename e.idx) ((B.rename e.idx).obs.tagged (l.rename e.idx) t x)) ((B.rename e.idx).ev (c.rename e.idx) ((B.rename e.idx).obs.tagged (l.rename e.idx) t x))
lemma abstractTest {v c} (a:(((World.mk H KY KP))).tm .v v) (b:(((World.mk H KY KP))).tm .v c)
    (read:OpenView ((World.mk H KY KP)) .x (testR (1:Fin 2)) [v] [c]):
    Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car
      (B.rPred L.code KY.code KP.code v) (B.rPred L.code KY.code KP.code c)):=by
  let R:=H.relFormed
  have typed {v} (d:(((World.mk H KY KP))).tm .v v):=H.at_rPred_typed KY KP d.1 d.2
  apply R.chan.predCmp_intro R.probe.carSort R.probe.carMode KY (typed a).1 (typed a).2 (typed b).1 (typed b).2
  intro Δ δ e x hx mx
  let u:=(((World.mk H KY KP))).future e
  let C:=u.H.relFormed
  have dx:u.tm .x x:=⟨by change Ty P Δ x (B.rename e.idx).xType; simpa only [xType,ProbeC.car_ren,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hx,mx⟩
  have dr:=C.chan.round_typed C.probe.carSort C.probe.carMode dx.1 dx.2
  have side {v} (d:(((World.mk H KY KP))).tm .v v):=u.H.at_rPred_evaluation u.Y u.Z (v_typed_ren (B:=B) e d.1) (e.moded d.2) dx.1 dx.2
  have eqv:=EquivF.trans (EquivF.trans (side a) (read _ _ e _ dr)) (side b).symm
  simpa only [rPred_interp,SF.evalRen,List.map_cons,List.map_nil,Setup.code_ren,QRoute.code_ren,ProbeC.car_ren,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using! eqv
abbrev testTag (i:Fin 3):F S 2:=.ev (.var 1) (.tag i (.var 0))
abbrev responseClause:=show SF.Clause [.v] (SF.propertyR:SF.F S _) _ from
    SF.carr (SF.sbinaryF (SF.spred SF.srTest)) (SF.cX (SF.carr (SF.sbinaryT SF.v0) (SF.carr (SF.sev SF.v1 (SF.stag 2 SF.v0)) (SF.catom (SF.sle (SF.spred (SF.sev SF.v2 (SF.stag 1 SF.v0))) SF.v0)))))
lemma responseView {v c} (a:(((World.mk H KY KP))).tm .v v) (b:(((World.mk H KY KP))).tm .v c)
    (view:∀ i:Fin 3,i ≠ 0 -> OpenView ((World.mk H KY KP)) .x (testTag i) [v] [c]):
    EquivF P Γ γ (B.at_propertyR L.code KY.code KP.code v) (B.at_propertyR L.code KY.code KP.code c):=by
  have cmp:=abstractTest H KY KP a b (view 1 (by decide))
  apply SF.clauseCongr responseClause ((World.mk H KY KP)) (a:=SF.World.args ((World.mk H KY KP)) [v]) (b:=SF.World.args ((World.mk H KY KP)) [c]) ⟨a,trivial⟩ ⟨b,trivial⟩
  intro Δ δ e
  let u:=(((World.mk H KY KP))).future e
  have typed {x} (h:(((World.mk H KY KP))).tm .v x):=u.H.at_rPred_typed u.Y u.Z (v_typed_ren (B:=B) e h.1) (e.moded h.2)
  have eqv:=RelC.Form.predComparison_ren (R:=B.rel) KY e cmp
  simp only [rPred_interp,evalRen,List.map_cons,List.map_nil] at eqv
  have A:=typed a
  have D:=typed b
  have ex:=u.H.relFormed.at_extensional_respect u.Y u.Z A.1 A.2 D.1 D.2 eqv
  apply imp_congr ⟨ex.1.prove,ex.2.prove⟩
  apply forall_congr'; intro x; apply forall_congr'; intro hx; apply forall_congr'; intro mx
  apply forall_congr'; intro hu
  have obs:=view 2 (by decide) _ _ e x ⟨hx,mx⟩
  have out:=u.H.relFormed.at_valid_elim u.Y u.Z hx mx A.1 A.2 D.1 D.2 hu eqv
  exact imp_congr ⟨obs.1.prove,obs.2.prove⟩ ⟨out.1.prove,out.2.prove⟩
lemma at_propertyR_respect {v c:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hc:Ty P Γ c B.predType) (mc:Moded γ c .data)
    (he:Agree B L.code P Γ γ v c):
    EquivF P Γ γ (B.at_propertyR L.code KY.code KP.code v) (B.at_propertyR L.code KY.code KP.code c):=
  responseView H KY KP ⟨hv,mv⟩ ⟨hc,mc⟩ (fun i hi _ _ e x dx => he.2 _ _ e i hi x dx.1 dx.2)
end Tagged
lemma at_propertyR_respect {v c:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hc:Ty P Γ c B.predType) (mc:Moded γ c .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.baseTy v c)):
    EquivF P Γ γ (B.at_propertyR L.code KY.code KP.code v) (B.at_propertyR L.code KY.code KP.code c):=
  by
  let p:Compared ((World.mk H KY KP)) v c:=⟨⟨hv,mv⟩,⟨hc,mc⟩,he⟩
  exact Tagged.responseView H KY KP p.left p.right (fun i _ _ _ e x dx => (p.future e).read (((((World.mk H KY KP))).future e).H.tagged_typed i dx.1 dx.2))
lemma at_property_respect (t:Fin 7) {v c:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hc:Ty P Γ c B.predType) (mc:Moded γ c .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.baseTy v c)):
    EquivF P Γ γ (B.at_property L.code KY.code KP.code t v) (B.at_property L.code KY.code KP.code t c):=by
  let p:Compared ((World.mk H KY KP)) v c:=⟨⟨hv,mv⟩,⟨hc,mc⟩,he⟩
  fin_cases t
  . exact supportView .invariant ((World.mk H KY KP)) p
  . exact supportView (.tagged false 0) ((World.mk H KY KP)) p
  . exact supportView (.tagged false 1) ((World.mk H KY KP)) p
  . exact supportView (.tagged false 2) ((World.mk H KY KP)) p
  . exact supportView (.tagged true 1) ((World.mk H KY KP)) p
  . exact supportView (.tagged true 2) ((World.mk H KY KP)) p
  . exact H.at_propertyR_respect KY KP hv mv hc mc he
end Form
end SpecC
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace SpecC
variable (B:SpecC S)
open PairC
variable (L:LogC S) (KY KP:QuantC S)
def at_diagBody (t:Fin 7):=(B.at_propertyBody L KY KP t).compose ((B.rel.probe.doubled).first.reencodeBody B.rel.predicate (B.rel.probe.rawType B.type))
end SpecC
namespace SpecC
variable (B:SpecC S)
open PairC
namespace Form
variable {B} {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g j h:Set S} (H:B.Form L I J k p n g j h)
  (KY:L.Route j) (KP:L.Route h)
include H
lemma at_diagBody_family (t:Fin 7):L.Family ((B.rel.probe.doubled).first.apply (B.rel.probe.rawType B.type)) (B.at_diagBody L.code KY.code KP.code t):=by
  obtain ⟨s,hs⟩:=(H.relFormed).probe.mainTriple.product.1
  have sort:=(H.relFormed.probe.pairFormed).first.sorted (H.relFormed.probe.raw_sorted H.type_sorted) s hs
  exact (H.at_propertyBody_family KY KP t).compose ((H.relFormed.probe.pairFormed).first.reencode_map H.relFormed.chan.predicate (H.relFormed.probe.raw_sorted H.type_sorted) (H.relFormed.probe.raw_mode H.type_mode) sort) sort
end Form
end SpecC
end
section
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S}
namespace ObsC
variable (O:ObsC S)
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {O:ObsC S}
    (H:O.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
variable {y z w:Tm S} (hy:Ty P Γ y O.car) (my:Moded γ y .data)
  (hz:Ty P Γ z O.car) (mz:Moded γ z .data)
  (hw:Ty P Γ w O.car) (mw:Moded γ w .data)
include H
lemma at_tagged_observe {i x:Tm S} (t:Fin 3)
    (hi:Ty P Γ i (O.rel.chan.predTy O.rel.probe.car)) (mi:Moded γ i .data)
    (hx:Ty P Γ x (O.rel.chan.logTy O.rel.probe.car)) (mx:Moded γ x .data):
    EquivF P Γ γ (O.at_observe L.code KY.code KP.code i (O.tagged L.code t x))
      (O.rel.at_le L.code KY.code KP.code i x):=by
  have hp:=Q.typed H.rel KY KP hi mi
  exact H.copies_formed.tagged_observe H.rel.probe.carSort H.rel.probe.carMode t hx mx hp.1 hp.2
include hy my hz mz in
lemma observeSections:Prov P Γ γ ((O.at_compare L.code KY.code KP.code) y z) ↔ ∀ Δ δ (e:Emb P Γ γ Δ δ) i,
      Ty P Δ i ((O.rel.binDom true).rename e.idx) ->
      Moded δ i .data -> EquivF P Δ δ
        ((O.rename e.idx).at_observe (L.rename e).code (KY.rename e).code (KP.rename e).code i (y.rename e.idx))
        ((O.rename e.idx).at_observe (L.rename e).code (KY.rename e).code (KP.rename e).code i (z.rename e.idx)):=by
  apply L.sectionRule KP (H.rel.binSorted true) (H.rel.binMode true)
      (H.at_compareBody_family KY KP hy my hz mz)
  intro Δ δ e i hi mi
  rw [at_compareBody_ren,at_compareBody_instantiate]
  have hi':Ty P Δ i ((O.rename e.idx).rel.binDom true):=by simpa only [RelC.binDom_ren,ObsC.rename] using hi
  have f {v} (t:Ty P Γ v O.car) (m:Moded γ v .data):=(H.rename e).at_observe_formula (KY.rename e) (KP.rename e) hi' mi (car_typed_ren (O:=O) e t) (e.moded m)
  exact ⟨(L.rename e).equivalent_of_iff (f hy my) (f hz mz),(L.rename e).iff_of_equivalent (f hy my) (f hz mz)⟩
include hy my hz mz in
lemma at_compare_intro
    (hh:∀ Δ δ (e:Emb P Γ γ Δ δ) i,
      Ty P Δ i ((O.rename e.idx).rel.chan.predTy (O.rename e.idx).rel.probe.car) ->
      Moded δ i .data -> EquivF P Δ δ
        ((O.rename e.idx).at_observe (L.rename e).code (KY.rename e).code (KP.rename e).code i (y.rename e.idx))
        ((O.rename e.idx).at_observe (L.rename e).code (KY.rename e).code (KP.rename e).code i (z.rename e.idx))):
    Prov P Γ γ ((O.at_compare L.code KY.code KP.code) y z):=(H.observeSections KY KP hy my hz mz).2 fun Δ δ e i hi mi => hh Δ δ e i (by change Ty _ _ _ ((O.rel.rename _).binDom true); simpa only [RelC.binDom_ren] using hi) mi
abbrev Point (P:Specification S) (Γ:Ctx S) (γ:Modes) (T:Tm S):=
  {a:Tm S // Ty P Γ a T /\ Moded γ a .data}
def meaning (L:Setup P Γ γ C):Setoid {a // L.Fml a} where
  r a b:=EquivF P Γ γ a.val b.val
  iseqv:=⟨fun a => a.2.equivalent_refl,fun h => h.symm,
    fun {a b c} h k => EquivF.trans h k⟩
def key {A:Tm S} (f:L.Fml A):Quotient (meaning L):=Quotient.mk _ ⟨A,f⟩
omit H Q in
lemma keyLaw {A B:Tm S} (f:L.Fml A) (g:L.Fml B):
    key f = key g ↔ EquivF P Γ γ A B:=⟨@Quotient.exact _ (meaning L) ⟨A,f⟩ ⟨B,g⟩,
    @Quotient.sound _ (meaning L) ⟨A,f⟩ ⟨B,g⟩⟩
def profile (a:(Point P Γ γ O.car)) (Δ δ) (e:Emb P Γ γ Δ δ)
    (i:Point P Δ δ ((O.rename e.idx).rel.binDom true)):=
  key ((H.rename e).at_observe_formula (KY.rename e) (KP.rename e) i.2.1 i.2.2
    (car_typed_ren (O:=O) e a.2.1) (e.moded a.2.2))
def stamp (a:(Point P Γ γ O.car)):=(key (H.bitInner_formula a.2.1 a.2.2),key (H.bitOuter_formula a.2.1 a.2.2))
omit H Q in
lemma splitProof {A B} (a:L.Fml A) (b:L.Fml B):
    Prov P Γ γ (L.conj A B) ↔ Prov P Γ γ A /\ Prov P Γ γ B:=
  ⟨fun h => ⟨L.conj_left a b h,L.conj_right a b h⟩,fun ⟨i,j⟩ => L.conj_intro a b i j⟩
omit H Q in
lemma bitProof {A B} (a:L.Fml A) (b:L.Fml B):
    Prov P Γ γ (L.iff A B) ↔ key a = key b:=
  (Iff.intro (L.equivalent_of_iff a b) (L.iff_of_equivalent a b)).trans (keyLaw a b).symm
lemma featuresLaw (a c:(Point P Γ γ O.car)):Prov P Γ γ ((O.at_ae L.code KY.code KP.code) a c) ↔ Prov P Γ γ ((O.at_compare L.code KY.code KP.code) a c) /\ stamp H a = stamp H c:=by
  have i:=H.bitInner_formula a.2.1 a.2.2; have j:=H.bitInner_formula c.2.1 c.2.2
  have o:=H.bitOuter_formula a.2.1 a.2.2; have p:=H.bitOuter_formula c.2.1 c.2.2
  have k:=H.at_compare_formula KY KP a.2.1 a.2.2 c.2.1 c.2.2
  change Prov _ _ _ (L.conj (L.iff _ _) (L.conj (L.iff _ _) _)) ↔ _
  rw [splitProof (L.iff_formula i j) (L.conj_formula (L.iff_formula o p) k),splitProof (L.iff_formula o p) k,bitProof i j,bitProof o p]
  simp only [stamp,Prod.mk.injEq]; tauto
include hy my hz mz in
lemma at_ae_intro
    (hi:EquivF P Γ γ (O.bitInner L.code y) (O.bitInner L.code z))
    (ho:EquivF P Γ γ (O.bitOuter L.code y) (O.bitOuter L.code z))
    (hc:Prov P Γ γ ((O.at_compare L.code KY.code KP.code) y z)):
    Prov P Γ γ ((O.at_ae L.code KY.code KP.code) y z):=
  (featuresLaw H KY KP ⟨_,hy,my⟩ ⟨_,hz,mz⟩).2 ⟨hc,Prod.ext ((keyLaw _ _).2 hi) ((keyLaw _ _).2 ho)⟩
def profileSet (bits:Bool):Setoid (Point P Γ γ O.car):=Setoid.ker fun a =>
  (profile H KY KP a,if bits then some (stamp H a) else none)
lemma reflection (b:Bool) (a c:(Point P Γ γ O.car)):
    Prov P Γ γ ((if b then (O.at_ae L.code KY.code KP.code) else (O.at_compare L.code KY.code KP.code)) a c) ↔ (profileSet H KY KP b).r a c:=by
  have cmpLaw:Prov P Γ γ ((O.at_compare L.code KY.code KP.code) a c) ↔ profile H KY KP a = profile H KY KP c:=by
    refine (H.observeSections KY KP a.2.1 a.2.2 c.2.1 c.2.2).trans ?_
    simp only [RelC.binDom_ren,funext_iff,profile,keyLaw,Subtype.forall,and_imp]
    rfl
  change _ ↔ (profile H KY KP a,if b then some (stamp H a) else none) = (profile H KY KP c,if b then some (stamp H c) else none)
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,stamp,Prod.mk.injEq,Option.some.injEq,and_true]
  . exact cmpLaw
  . exact (featuresLaw H KY KP a c).trans (by simp only [stamp,Prod.mk.injEq,cmpLaw])
abbrev FeatureClass (b:Bool):=Quotient (profileSet H KY KP b)
def classify (b:Bool) (a:(Point P Γ γ O.car)):FeatureClass H KY KP b:=Quotient.mk _ a
lemma classLaw (b:Bool) (a c:(Point P Γ γ O.car)):
    Prov P Γ γ ((if b then (O.at_ae L.code KY.code KP.code) else (O.at_compare L.code KY.code KP.code)) a c) ↔ classify H KY KP b a = classify H KY KP b c:=
  (reflection H KY KP b a c).trans ⟨Quotient.sound,Quotient.exact⟩
lemma contextElim (b:Bool) (a c:(Point P Γ γ O.car)) (D:FeatureClass H KY KP b -> Prop)
    (h:Prov P Γ γ ((if b then (O.at_ae L.code KY.code KP.code) else (O.at_compare L.code KY.code KP.code)) a c)):
    D (classify H KY KP b a) -> D (classify H KY KP b c):=
  fun d => ((classLaw H KY KP b a c).1 h) ▸ d
include hy my in
lemma at_ae_refl :Prov P Γ γ ((O.at_ae L.code KY.code KP.code) y y):=
  (classLaw H KY KP true ⟨y,hy,my⟩ ⟨y,hy,my⟩).2 rfl
include hy my hz mz in
lemma at_ae_symm (e0:Prov P Γ γ ((O.at_ae L.code KY.code KP.code) y z)):Prov P Γ γ ((O.at_ae L.code KY.code KP.code) z y):=
  (classLaw H KY KP true ⟨z,hz,mz⟩ ⟨y,hy,my⟩).2 ((classLaw H KY KP true ⟨y,hy,my⟩ ⟨z,hz,mz⟩).1 e0).symm
include hy my hz mz hw mw in
lemma at_ae_trans (e0:Prov P Γ γ ((O.at_ae L.code KY.code KP.code) y z)) (e1:Prov P Γ γ ((O.at_ae L.code KY.code KP.code) z w)):Prov P Γ γ ((O.at_ae L.code KY.code KP.code) y w):=
  (classLaw H KY KP true ⟨y,hy,my⟩ ⟨w,hw,mw⟩).2 (contextElim H KY KP true ⟨z,hz,mz⟩ ⟨w,hw,mw⟩ (Eq (classify H KY KP true ⟨y,hy,my⟩)) e1 ((classLaw H KY KP true ⟨y,hy,my⟩ ⟨z,hz,mz⟩).1 e0))
def taggedPt (t:Fin 3) (x:(Point P Γ γ (O.rel.chan.logTy O.rel.probe.car))):(Point P Γ γ O.car):=⟨_,H.tagged_typed t x.2.1 x.2.2⟩
def orderKey (x:(Point P Γ γ (O.rel.chan.logTy O.rel.probe.car))) (Δ δ) (e:Emb P Γ γ Δ δ) (i:Point P Δ δ ((O.rename e.idx).rel.binDom true)):=
  key ((H.rename e).rel.at_le_formula (KY.rename e) (KP.rename e) i.2.1 i.2.2
    (RelC.Form.x_typed_ren (R:=O.rel) e x.2.1) (e.moded x.2.2))
lemma taggedKey (t:Fin 3) (x:(Point P Γ γ (O.rel.chan.logTy O.rel.probe.car))):profile H KY KP (taggedPt H t x) = orderKey H KY KP x:=by
  funext Δ δ e i; apply (keyLaw _ _).2
  simpa only [taggedPt,tagged_ren,Setup.code_ren] using (H.rename e).at_tagged_observe (KY.rename e) (KP.rename e) t i.2.1 i.2.2
    (RelC.Form.x_typed_ren (R:=O.rel) e x.2.1) (e.moded x.2.2)
lemma taggedLaw (b:Bool) (t u:Fin 3) (h:b = true -> t = u) (x z:(Point P Γ γ (O.rel.chan.logTy O.rel.probe.car))):
    Prov P Γ γ ((if b then (O.at_ae L.code KY.code KP.code) else (O.at_compare L.code KY.code KP.code)) (taggedPt H t x) (taggedPt H u z)) ↔ Prov P Γ γ ((O.rel.at_xCompare L.code KY.code KP.code) x z):=by
  refine (reflection H KY KP b _ _).trans (Iff.trans ?_ (H.rel.compareLaw KY KP x.2.1 x.2.2 z.2.1 z.2.2).symm)
  let a:=taggedPt H t x; let c:=taggedPt H u z
  change (profile H KY KP a,if b then some (stamp H a) else none) = (profile H KY KP c,if b then some (stamp H c) else none) ↔ _
  rw [taggedKey H KY KP t x,taggedKey H KY KP u z,Prod.mk.injEq]
  have bits:(if b then some (stamp H (taggedPt H t x)) else none) = (if b then some (stamp H (taggedPt H u z)) else none):=by
    cases b with
    | false => rfl
    | true =>
      cases h rfl
      apply congrArg some; apply Prod.ext <;> apply (keyLaw _ _).2
      . exact L.signed_agree (t == 1) (H.bitInner_formula (taggedPt H t x).2.1 (taggedPt H t x).2.2) (H.bitInner_formula (taggedPt H t z).2.1 (taggedPt H t z).2.2) (H.tagged_bitInner t x.2.1 x.2.2) (H.tagged_bitInner t z.2.1 z.2.2)
      . exact L.signed_agree (t == 2) (H.bitOuter_formula (taggedPt H t x).2.1 (taggedPt H t x).2.2) (H.bitOuter_formula (taggedPt H t z).2.1 (taggedPt H t z).2.2) (H.tagged_bitOuter t x.2.1 x.2.2) (H.tagged_bitOuter t z.2.1 z.2.2)
  rw [and_iff_left bits]
  constructor
  . intro k Δ δ e i hi mi
    exact (keyLaw _ _).1 (congrFun (congrFun (congrFun (congrFun k Δ) δ) e) ⟨i,hi,mi⟩)
  . intro k; funext Δ δ e i; exact (keyLaw _ _).2 (k Δ δ e i i.2.1 i.2.2)
lemma tagEquiv (b:Bool) (t u:Fin 3) (h:b = true -> t = u) (x z:(Point P Γ γ (O.rel.chan.logTy O.rel.probe.car))):
    EquivF P Γ γ ((if b then (O.at_ae L.code KY.code KP.code) else (O.at_compare L.code KY.code KP.code)) (taggedPt H t x) (taggedPt H u z)) ((O.rel.at_xCompare L.code KY.code KP.code) x z):=by
  have f:L.Fml ((if b then (O.at_ae L.code KY.code KP.code) else (O.at_compare L.code KY.code KP.code)) (taggedPt H t x) (taggedPt H u z)):=by
    have a:=(taggedPt H t x).property; have c:=(taggedPt H u z).property
    cases b
    . exact H.at_compare_formula KY KP a.1 a.2 c.1 c.2
    . exact H.at_ae_formula KY KP a.1 a.2 c.1 c.2
  apply f.equivalent_of_future (H.rel.at_xCompare_formula KY KP x.2.1 x.2.2 z.2.1 z.2.2)
  all_goals
    intro Δ δ e p
    have k:=taggedLaw (H.rename e) (KY.rename e) (KP.rename e) b t u h
      ⟨_,RelC.Form.x_typed_ren (R:=O.rel) e x.2.1,e.moded x.2.2⟩
      ⟨_,RelC.Form.x_typed_ren (R:=O.rel) e z.2.1,e.moded z.2.2⟩
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,taggedPt,at_compare_ren,at_ae_ren,RelC.at_xCompare_ren,tagged_ren,Setup.code_ren] at p k ⊢ <;> first | exact k.mp p | exact k.mpr p
lemma at_ae_tagged_same {x z:Tm S} (t:Fin 3)
    (hx:Ty P Γ x ((O.rel.chan.logTy O.rel.probe.car))) (mx:Moded γ x .data)
    (hz:Ty P Γ z ((O.rel.chan.logTy O.rel.probe.car))) (mz:Moded γ z .data):
    EquivF P Γ γ ((O.at_ae L.code KY.code KP.code) (O.tagged L.code t x) (O.tagged L.code t z))
      (O.rel.at_xCompare L.code KY.code KP.code x z):=tagEquiv H KY KP true t t (fun _ => rfl) ⟨x,hx,mx⟩ ⟨z,hz,mz⟩
end Form
end ObsC
end
section
namespace RelC
universe u
variable {S:Type u} (R:RelC S)
def envEq (L:LogC S) (K:QuantC S) (A m a y:Tm S):=
  R.chan.relation L K (R.baseTy A) (R.rotatedQuery L 0 A m) a y
def envAnchor (L:LogC S) (K:QuantC S) (A m a:Tm S):=
  R.chan.classPred L K (R.baseTy A) (R.rotatedQuery L 0 A m) a
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S} (H:R.Form L I J k p n g j h)
  (K:L.Route h) {A m a:Tm S}
  (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
  (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
  (ha:Ty P Γ a (R.chan.logTy (R.baseTy A))) (ma:Moded γ a .data)
include H K hA mA hm mm ha ma
lemma envTyped:Ty P Γ (R.envAnchor L.code K.code A m a) (R.chan.predTy (R.baseTy A)) /\
    Moded γ (R.envAnchor L.code K.code A m a) .data:=by
  obtain ⟨s,hs⟩:=H.probe.funTriple.domain.1
  exact H.chan.classPred_typed K (H.base_sorted hA) (H.base_mode mA)
    (H.rotatedFamily hA mA hm mm K.triple.domain.1 0) ha ma (H.probe.raw_sorted hA s hs)
end Form
end RelC
end
end OMA.S_wpc_barendregt_geuvers_klop.Labelled
section
namespace OMA
namespace S_wpc_barendregt_geuvers_klop.Labelled
section
universe u
variable {S:Type u} {P:Specification S}
namespace SpecC
variable (B:SpecC S)
def predCmp (L:LogC S) (KY:QuantC S) (v w:Tm S):=
  B.rel.chan.predCmp L KY B.baseTy v w
lemma predCmp_sub (L:LogC S) (KY:QuantC S) (v w:Tm S) (σ:SubEnv S):
    (B.predCmp L KY v w).subst (σ) = (B.subst σ).predCmp (L.subst σ) (KY.subst σ) (v.subst σ) (w.subst σ):=by
  simp only [predCmp,ChanC.predCmp_sub,baseTy_sub,SpecC.subst,rel,ObsC.subst,RelC.chan,RelC.subst,ChanC.subst,ProbeC.subst]
  try rfl
abbrev predCmp_ren (L:LogC S) (KY:QuantC S) (v w:Tm S) (ρ:Nat -> Nat):=
  (by have h:=(B.predCmp_sub L KY v w (Tm.var ∘ ρ)); simp [Tm.sub_var_ren] at h; exact h:_)
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma predCmp_formula {v w:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hw:Ty P Γ w B.predType) (mw:Moded γ w .data):
    L.Fml (B.predCmp L.code KY.code v w):=
  H.relFormed.chan.predCmp_formula H.base_sorted H.base_mode KY hv mv hw mw
end Form
end SpecC
namespace Setup
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    (L:Setup P Γ γ C) {A A' B B':Tm S}
lemma recover_equivalent (hA:L.Fml A) (hA':L.Fml A')
    (hB:L.Fml B) (hB':L.Fml B')
    (eA:EquivF P Γ γ A A') (eB:EquivF P Γ γ B B'):
    EquivF P Γ γ (L.code.cond A B (L.neg B)) (L.code.cond A' B' (L.neg B')):=by
  apply L.equivalent_of_iff (L.cond_formula hA hB (L.neg_formula hB))
    (L.cond_formula hA' hB' (L.neg_formula hB'))
  refine L.cert ![⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩,⟨_,?_⟩] [.equiv (.atom 0) (.atom 1),.equiv (.atom 2) (.atom 3)] (.iff (.cond (.atom 0) (.atom 2) (.neg (.atom 2))) (.cond (.atom 1) (.atom 3) (.neg (.atom 3)))) rfl ⟨eA,eB,trivial⟩ <;> assumption
end Setup
namespace SpecC
variable (B:SpecC S)
def round (y:Tm S):=B.rel.chan.round B.baseTy y
lemma round_ren (y:Tm S) (ρ:Nat -> Nat):
    (B.round y).rename ρ = (B.rename ρ).round (y.rename ρ):=by
  simp only [round,ChanC.round_ren,baseTy_ren,SpecC.rename,rel,
    ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename]
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma round_typed {y:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    Ty P Γ (B.round y) B.yType /\ Moded γ (B.round y) .data:=by
  have hh:=H.relFormed.chan.round_typed H.base_sorted H.base_mode (H.shape ▸ hy) my
  exact ⟨H.shape.symm ▸ hh.1,hh.2⟩
lemma middle_sorted:SortAt P Γ (B.obs.copies.middleType B.rel.probe.car) p:=
  H.obs.inner.sorted (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort)
lemma middle_mode:Moded γ (B.obs.copies.middleType B.rel.probe.car) .data:=
  H.obs.inner.mode (H.relFormed.probe.raw.mode H.relFormed.probe.carMode)
lemma outer_eval_round {y Q:Tm S}
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data)
    (hQ:L.Family (B.obs.copies.middleType B.rel.probe.car) Q):
    EquivF P Γ γ
      (B.obs.outer.eval (B.obs.copies.middleType B.rel.probe.car) (B.round y) Q)
      (B.obs.outer.eval (B.obs.copies.middleType B.rel.probe.car) y Q):=by
  have hq:=(H.obs.outer.first.sound H.middle_sorted H.middle_mode).1 Q hQ
  have he:=H.relFormed.chan.primitive_round H.base_sorted H.base_mode
    (H.shape ▸ hy) my (H.outer_first_shape ▸ hq.1) hq.2
  simpa only [PairC.eval,H.outer_second_shape,H.outer_first_shape,round,RelC.chan] using he
lemma bitOuter_round {y:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    EquivF P Γ γ (B.obs.bitOuter L.code (B.round y)) (B.obs.bitOuter L.code y):=
  H.outer_eval_round hy my (.constant L.top_formula)
lemma outer_recover_round {y Q:Tm S}
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data)
    (hQ:L.Family (B.obs.copies.middleType B.rel.probe.car) Q):
    EquivF P Γ γ
      (B.obs.outer.recover L.code (B.obs.copies.middleType B.rel.probe.car) (B.round y) Q)
      (B.obs.outer.recover L.code (B.obs.copies.middleType B.rel.probe.car) y Q):=by
  have hr:=H.round_typed hy my
  exact L.recover_equivalent (H.obs.bitOuter_formula hr.1 hr.2) (H.obs.bitOuter_formula hy my)
    (H.obs.outer.eval_formula H.middle_sorted H.middle_mode hr.1 hr.2 hQ)
    (H.obs.outer.eval_formula H.middle_sorted H.middle_mode hy my hQ)
    (H.bitOuter_round hy my) (H.outer_eval_round hy my hQ)
lemma bitInner_round {y:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    EquivF P Γ γ (B.obs.bitInner L.code (B.round y)) (B.obs.bitInner L.code y):=
  H.outer_recover_round hy my (H.obs.inner.bitBody_family
    (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort)
    (H.relFormed.probe.raw.mode H.relFormed.probe.carMode))
end Form
end SpecC
end
end S_wpc_barendregt_geuvers_klop.Labelled
end OMA
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled
universe u
variable {S:Type u} {P:Specification S}
namespace SpecC.Form
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma comparison_intro {v c:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data)
    (hc:Ty P Γ c B.predType) (mc:Moded γ c .data)
    (hh:∀ Δ δ (e:Emb P Γ γ Δ δ) y,
      Ty P Δ y (B.rename e.idx).yType -> Moded δ y .data ->
      EquivF P Δ δ ((B.rename e.idx).ev (v.rename e.idx) y) ((B.rename e.idx).ev (c.rename e.idx) y)):
    Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.baseTy v c):=by
  apply H.relFormed.chan.predCmp_intro H.base_sorted H.base_mode KY hv mv hc mc
  intro Δ δ e y hy my
  have hhshape:(B.rename e.idx).yType = (B.rel.chan.rename e.idx).logTy (B.baseTy.rename e.idx):=by
    rw [← ChanC.logTy_ren,← H.shape,yType_ren]
  simpa only [ev,baseTy_ren,SpecC.rename,rel,ObsC.rename,
    RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hh Δ δ e y (hhshape.symm ▸ hy) my
lemma comparison_refl {v:Tm S}
    (hv:Ty P Γ v B.predType) (mv:Moded γ v .data):
    Prov P Γ γ (B.predCmp L.code KY.code v v):=by
  apply H.comparison_intro KY hv mv hv mv
  intro Δ δ e y hy my
  exact ((H.rename e).ev_formula (v_typed_ren (B:=B) e hv) (e.moded mv) hy my).equivalent_refl
end
end SpecC.Form
end OMA.S_wpc_barendregt_geuvers_klop.Labelled
end
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled
section
namespace PairC
variable {S:Type u} (D:PairC S) (U:DWrap S true)
def packet (L:LogC S) (T p r:Tm S):=D.reader U L T 1 (fun i => if i.1 then p else r)
def packetType (T:Tm S):=D.first.apply (D.car T)
def packetKey (L:LogC S) (i:Word 3) (T p r:Tm S):=
  D.rot.addr L (D.packetType T) (D.packet U L T p r) 3 i
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
  {L:Setup P Γ γ C} {I J K:Set S} {D U} (d:D.Form L I J I) (u:U.Form L I K)
  {T:Tm S} (ht:SortAt P Γ T I) (mt:Moded γ T .data)
include d ht mt u
lemma packetSpec (p r:Datum P Γ γ (U.apply T)):
  let w:=D.packet U L.code T p r
  (Ty P Γ w (D.packetType T) /\ Moded γ w .data) /\
    ∀ (b:Bool) (x:Datum P Γ γ T),EquivF P Γ γ
      (D.first.observe (D.car T) w (D.addr L.code T x 1 (b,())))
      (U.observe T (if b then p.val else r.val) x):=by
  let f (i:Word 1):Datum P Γ γ (U.apply T):=if i.1 then p else r
  have s:=d.readerSpec ht mt u 1 f
  have e (i:Word 1):(f i).val = (if i.1 then p.val else r.val):=by rcases i with ⟨b,i⟩; cases b <;> rfl
  refine ⟨by simpa only [packet,e,packetType,layer] using s.1,?_⟩
  intro b x
  simpa only [packet,e,layer] using s.2 (b,()) x
end Form
end PairC
end
section
namespace PairC
universe u
variable {S:Type u}
inductive Read where | direct (side:Bool) | cont
namespace Read
variable (D:PairC S) (U:DWrap S true) (l:LogC S) (T:Tm S)
def source:Read -> Tm S | .direct _ => D.packetType T | .cont => D.single T
def eval (w a:Tm S):Read -> Tm S
  | .direct b => D.first.observe (D.car T) w (D.emb l b T a)
  | .cont => D.access2 U l T w a
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C} {I J K:Set S}
def Arg (P:Specification S) (Γ:Ctx S) (γ:Modes) (a:Tm S):Read -> Prop
  | .direct _ => Ty P Γ a T /\ Moded γ a .data
  | .cont => DataMap P Γ γ (D.paramType T) (U.apply T) a
variable {D U T} (d:D.Form L I J I) (u:U.Form L I K) (ht:SortAt P Γ T I) (mt:Moded γ T .data)
include d u ht mt
lemma typed (k:Read) (w:Datum P Γ γ (k.source D T)) {a} (arg:k.Arg D U T P Γ γ a) (hi:I.Nonempty):L.Fml (k.eval D U L.code T w a):=by
  cases k with
  | direct b => exact (d.first.sound (d.sorted ht) (d.mode mt)).2 _ _ w.2.1 w.2.2 (d.emb_typed ht mt b arg.1 arg.2)
  | cont => exact d.accessFormula ht mt u w arg hi
def input (k:Read):Type _:=match k with
  | .direct _ => Datum P Γ γ (U.apply T) × Datum P Γ γ (U.apply T)
  | .cont => Datum P Γ γ (D.paramType T) × Datum P Γ γ T
def pack:(k:Read) -> input (P:=P) (Γ:=Γ) (γ:=γ) (U:=U) (D:=D) (T:=T) k -> Tm S
  | .direct _,(p,q) => D.packet U l T p q
  | .cont,(m,c) => D.store l T m c
def answer (a:Tm S):(k:Read) -> input (P:=P) (Γ:=Γ) (γ:=γ) (U:=U) (D:=D) (T:=T) k -> Tm S
  | .direct b,(p,q) => U.observe T (if b then p.val else q.val) a
  | .cont,(m,c) => U.observe T (a.instantiate m) c
lemma beta (k:Read) (x:k.input (P:=P) (Γ:=Γ) (γ:=γ) (U:=U) (D:=D) (T:=T)) {a} (arg:k.Arg D U T P Γ γ a) (hi:I.Nonempty):
    EquivF P Γ γ (k.eval D U L.code T (k.pack L.code x) a) (k.answer a x):=by
  cases k with
  | direct b => exact (d.packetSpec u ht mt x.1 x.2).2 b ⟨a,arg⟩
  | cont => exact d.accessBeta ht mt u x.1 x.2 arg hi
end Read
end PairC
end
section
namespace SpecC.Form
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (Y:L.Route j)
  (Z:L.Route h)
namespace Reader
variable (B) (l:LogC S)
def zeroRaw (z:Tm S):=B.obs.outer.emb l false (B.obs.copies.middleType B.rel.probe.car) (B.obs.inner.emb l false (B.obs.copies.firstType B.rel.probe.car) z)
def tap (b:Bool) (w z:Tm S):=
  (PairC.Read.direct b).eval B.rel.probe.doubled B.rel.chan.predicate l (B.rel.probe.rawType B.type) w ((B.rel.chan.toRaw B.baseTy) (zeroRaw B l z))
def cb (b:Bool) (w:Tm S):=tap (B.rename Nat.succ) (l.rename Nat.succ) b (w.rename Nat.succ) (.var 0)
lemma tap_sub (b:Bool) (w z:Tm S) (σ:SubEnv S):
    (tap B l b w z).subst σ = tap (B.subst σ) (l.subst σ) b (w.subst σ) (z.subst σ):=by
  simp only [tap,PairC.Read.eval,zeroRaw,DWrap.observe_sub,PairC.emb_sub,ChanC.toRaw_sub,CopyC.middleType_sub,CopyC.firstType_sub,PairC.car_sub,baseTy_sub,ProbeC.car_sub,ProbeC.rawType_sub]
  rfl
lemma tap_ren (b:Bool) (w z:Tm S) (ρ:Nat -> Nat):
    (tap B l b w z).rename ρ = tap (B.rename ρ) (l.rename ρ) b (w.rename ρ) (z.rename ρ):=
  (by have h:=tap_sub B l b w z (Tm.var ∘ ρ); simp [Tm.sub_var_ren] at h; exact h:_)
lemma cb_inst (b:Bool) (w z:Tm S):(cb B l b w).instantiate z = tap B l b w z:=by
  simp only [cb,Tm.instantiate,tap_sub,SpecC.instRaise,LogC.instRaise,Tm.sub_lift_single,Tm.subst,Tm.single]
lemma cb_ren (b:Bool) (w:Tm S) (ρ:Nat -> Nat):(cb B l b w).rename (Tm.liftRen ρ) = cb (B.rename ρ) (l.rename ρ) b (w.rename ρ):=by
  simp only [cb,tap_ren,SpecC.ren_comp,LogC.ren_comp,Tm.ren_comp,Tm.rename,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen]; rfl
variable {B l}
include H
lemma focus (z:PairC.Datum P Γ γ (B.obs.copies.firstType B.rel.probe.car)):
    Spine.Data P Γ γ ((B.rel.chan.toRaw B.baseTy) (zeroRaw B L.code z)) (B.rel.probe.rawType B.type):=by
  let d:=H.relFormed.probe
  let c:=H.relFormed.chan
  have i:=H.obs.inner.emb_typed (d.raw.sorted d.carSort) (d.raw.mode d.carMode) false z.2.1 z.2.2
  have o:=H.obs.outer.emb_typed H.middle_sorted H.middle_mode false i.1 i.2
  exact c.toRaw_typed H.base_sorted H.base_mode (H.shape ▸ o.1) o.2
lemma scope (b:Bool) (w:PairC.Datum P Γ γ ((B.rel.probe.doubled).packetType (B.rel.probe.rawType B.type))):
    L.Family (B.obs.copies.firstType B.rel.probe.car) (cb B L.code b w):=by
  apply PairC.observeScope w
  intro Δ δ e z hw
  rw [cb_ren,cb_inst]
  let h:=H.rename e
  let d:=h.relFormed.probe
  let c:=h.relFormed.chan
  simp only [PairC.packetType,DWrap.apply_ren,PairC.car_ren,ProbeC.rawType_ren] at hw
  obtain ⟨z,hz,mz⟩:=z
  rw [CopyC.firstType_ren,ProbeC.car_ren] at hz
  exact PairC.Read.typed d.pairFormed c.predicate (c.raw_sorted h.base_sorted) (c.raw_mode h.base_mode)
    (.direct b) ⟨_,hw⟩ (focus h ⟨_,hz,mz⟩) d.funTriple.domain.1
variable (B) in
def getBody (l:LogC S) (b:Bool) (w:Tm S):=B.obs.outer.recBody l (B.obs.copies.middleType B.rel.probe.car) (B.obs.inner.recBody l (B.obs.copies.firstType B.rel.probe.car) (cb B l b w))
variable (B) in
def body (l:LogC S) (w:Tm S):=
  (l.rename Nat.succ).cond (B.obs.outer.bitBody l (B.obs.copies.middleType B.rel.probe.car)) (getBody B l false w)
   ((l.rename Nat.succ).cond (B.obs.outer.recBody l (B.obs.copies.middleType B.rel.probe.car) (B.obs.inner.bitBody l (B.obs.copies.firstType B.rel.probe.car))) (getBody B l true w) (l.bottom.rename Nat.succ))
variable (B) in
def pred (l:LogC S) (w:Tm S):=B.rel.chan.pred B.baseTy (body B l w)
variable {w x:Tm S} (hw:Ty P Γ w (B.rel.probe.doubled.packetType (B.rel.probe.rawType B.type))) (mw:Moded γ w .data)
include hw mw
lemma bodyFam:L.Family B.yType (body B L.code w):=by
  have f (b:Bool):=H.obs.outer.recBody_family H.middle_sorted H.middle_mode (H.obs.inner.recBody_family (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort) (H.relFormed.probe.raw.mode H.relFormed.probe.carMode) (scope H b ⟨_,hw,mw⟩))
  exact (H.obs.outer.bitBody_family H.middle_sorted H.middle_mode).code_cond (f false)
    ((H.obs.outer.recBody_family H.middle_sorted H.middle_mode (H.obs.inner.bitBody_family (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort) (H.relFormed.probe.raw.mode H.relFormed.probe.carMode))).code_cond (f true) (.constant L.bottom_formula))
lemma predTyped:Ty P Γ (pred B L.code w) B.predType /\ Moded γ (pred B L.code w) .data:=by
  obtain ⟨s,hs⟩:=H.relFormed.probe.funTriple.domain.1
  exact H.relFormed.chan.pred_typed H.base_sorted H.base_mode (H.shape ▸ bodyFam H hw mw) (H.relFormed.probe.raw_sorted H.type_sorted s hs)
lemma recoverFocus (b:Bool) (t:Fin 3) (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    Spine.Step L ((fun b y => B.obs.outer.recover L.code (B.obs.copies.middleType B.rel.probe.car) y (B.obs.inner.recBody L.code (B.obs.copies.firstType B.rel.probe.car) (cb B L.code b w))) b (B.round ((B.obs.tagged L.code) t x))) (tap B L.code b w ((B.rel.chan.toRaw B.rel.probe.car) x)):=by
  let fam:=scope H b ⟨_,hw,mw⟩
  have z:=H.relFormed.chan.toRaw_typed H.relFormed.probe.carSort H.relFormed.probe.carMode hx mx
  have i:=H.obs.inner.emb_typed (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort) (H.relFormed.probe.raw.mode H.relFormed.probe.carMode) (t == 1) z.1 z.2
  have y:=H.tagged_typed t hx mx
  have yr:=H.round_typed y.1 y.2
  have f:=H.obs.inner.recBody_family (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort) (H.relFormed.probe.raw.mode H.relFormed.probe.carMode) fam
  have r:=H.outer_recover_round y.1 y.2 f
  have a:=H.obs.outer.recoveryStep H.middle_sorted H.middle_mode (t == 2) i.1 i.2 f
  rw [PairC.recBody_instantiate] at a
  have c:=H.obs.inner.recoveryStep (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort) (H.relFormed.probe.raw.mode H.relFormed.probe.carMode) (t == 1) z.1 z.2 fam
  rw [cb_inst] at c
  have fr:=H.obs.outer.rec_formula H.middle_sorted H.middle_mode yr.1 yr.2 f
  exact (⟨fr,a.src,r⟩:Spine.Step L _ _).trans (a.trans c)
lemma tagStep (b:Bool) (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    Spine.Step L (B.ev (pred B L.code w) ((B.obs.tagged L.code) (if b then 1 else 2) x)) (tap B L.code b w ((B.rel.chan.toRaw B.rel.probe.car) x)):=by
  let t:Fin 3:=if b then 1 else 2
  have ht:=H.tagged_typed t hx mx
  have hr:=H.round_typed ht.1 ht.2
  obtain ⟨s,hs⟩:=H.relFormed.probe.funTriple.domain.1
  obtain ⟨pt,read⟩:=H.relFormed.chan.comprehend H.base_sorted H.base_mode (H.shape ▸ bodyFam H hw mw) (H.relFormed.probe.raw_sorted H.type_sorted s hs)
  have fe:=H.ev_formula (v:=pred B L.code w) pt.1 pt.2 ht.1 ht.2
  have beta:=read (H.shape ▸ ht.1) ht.2
  have eq (l:LogC S) (a c d v:Tm S):((l.rename Nat.succ).cond a c d).instantiate v = l.cond (a.instantiate v) (c.instantiate v) (d.instantiate v):=by simp only [Tm.instantiate,LogC.cond_sub,LogC.instRaise]
  simp only [body,getBody,eq,PairC.bitBody_instantiate,PairC.recBody_instantiate,Tm.instRaise] at beta
  have o:=H.obs.bitOuter_formula hr.1 hr.2
  have i:=H.obs.bitInner_formula hr.1 hr.2
  have g (a:Bool):=H.obs.outer.rec_formula H.middle_sorted H.middle_mode hr.1 hr.2 (H.obs.inner.recBody_family (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort) (H.relFormed.probe.raw.mode H.relFormed.probe.carMode) (scope H a ⟨_,hw,mw⟩))
  have br:=L.cond_formula i (g true) L.bottom_formula
  have os:=(L.sign_equivalent (t == 2) o (H.obs.bitOuter_formula ht.1 ht.2) (H.bitOuter_round ht.1 ht.2)).2.prove (H.obs.tagged_bitOuter t hx mx)
  have isg:=(L.sign_equivalent (t == 1) i (H.obs.bitInner_formula ht.1 ht.2) (H.bitInner_round ht.1 ht.2)).2.prove (H.obs.tagged_bitInner t hx mx)
  have rr:=recoverFocus H hw mw b t hx mx
  refine Spine.Step.trans (show Spine.Step L _ _ from ⟨fe,rr.src,?_⟩) rr
  cases b with
  | true => exact L.cond_yes i (g true) L.bottom_formula fe (L.cond_no o (g false) br fe beta os) isg
  | false => exact L.cond_yes o (g false) br fe beta os
omit hw mw in
lemma packetRead (b:Bool) {q r a:Tm S} (hq:Ty P Γ q B.predType) (mq:Moded γ q .data) (hr:Ty P Γ r B.predType) (mr:Moded γ r .data)
    (ha:Ty P Γ a B.yType) (ma:Moded γ a .data)
    (rhs:∀ y,Ty P Γ y B.yType -> Moded γ y .data -> EquivF P Γ γ (B.ev r y) ((B.obs.at_ae L.code Y.code Z.code) a y))
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    let w:=B.rel.probe.doubled.packet B.rel.chan.predicate L.code (B.rel.probe.rawType B.type) q r
    EquivF P Γ γ (B.ev (pred B L.code w) ((B.obs.tagged L.code) (if b then 1 else 2) x)) (if b then B.ev q ((B.obs.tagged L.code) 0 x) else (B.obs.at_ae L.code Y.code Z.code) a ((B.obs.tagged L.code) 0 x)):=by
  let c:=H.relFormed.chan
  let d:=H.relFormed.probe
  have s:=d.pairFormed.packetSpec c.predicate (c.raw_sorted H.base_sorted) (c.raw_mode H.base_mode) ⟨q,hq,mq⟩ ⟨r,hr,mr⟩
  have t:=H.tagged_typed 0 hx mx
  have rr:=tagStep H s.1.1 s.1.2 b hx mx
  have z:=c.toRaw_typed d.carSort d.carMode hx mx
  have p:=s.2 b ⟨_,focus H ⟨_,z⟩⟩
  cases b with
  | true => exact EquivF.trans rr.cut p
  | false =>
    exact EquivF.trans
      (EquivF.trans rr.cut p) (rhs _ t.1 t.2)
end Reader
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} [Q:ProbeSem S] {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (Y:L.Route j)
  (Z:L.Route h)
namespace Reader
lemma cb_sub (l:LogC S) (b:Bool) (w:Tm S) (σ:SubEnv S):(cb B l b w).subst (Tm.liftSub σ) = cb (B.subst σ) (l.subst σ) b (w.subst σ):=by
  simp only [cb,tap_sub,SpecC.sub_ren,SpecC.ren_sub,LogC.sub_ren,LogC.ren_sub,Tm.sub_ren,Tm.ren_sub,Tm.subst,Tm.liftSub]; rfl
lemma pred_ren (l:LogC S) (w:Tm S) (ρ:Nat -> Nat):(pred B l w).rename ρ = pred (B.rename ρ) (l.rename ρ) (w.rename ρ):=by
  simp only [pred,ChanC.pred_ren,body,getBody,LogC.cond_ren,PairC.bitBody_ren,PairC.recBody_ren,CopyC.middleType_ren,CopyC.firstType_ren,ProbeC.car_ren,baseTy_ren,cb_ren,LogC.ren_comp,Tm.ren_comp,LogC.ren_bottom,Tm.liftRen]; rfl
lemma pred_sub (l:LogC S) (w:Tm S) (σ:SubEnv S):(pred B l w).subst σ = pred (B.subst σ) (l.subst σ) (w.subst σ):=by
  simp only [pred,ChanC.pred_sub,body,getBody,LogC.cond_sub,PairC.bitBody_sub,PairC.recBody_sub,CopyC.middleType_sub,CopyC.firstType_sub,ProbeC.car_sub,baseTy_sub,cb_sub,LogC.sub_ren,LogC.ren_sub,Tm.sub_ren,Tm.ren_sub,LogC.sub_bottom]; rfl
variable (B) in
def leafBody (l:LogC S) (y z:QuantC S):=(B.rename Nat.succ).at_propertyR (l.rename Nat.succ) (y.rename Nat.succ) (z.rename Nat.succ) (pred (B.rename Nat.succ) (l.rename Nat.succ) (.var 0))
lemma leaf_inst (l:LogC S) (y z:QuantC S) (w:Tm S):(leafBody B l y z).instantiate w = B.at_propertyR l y z (pred B l w):=by
  simp only [leafBody,Tm.instantiate,at_propertyR,SF.evalSub,List.map_cons,List.map_nil,pred_sub,SpecC.instRaise,LogC.instRaise,QuantC.instRaise,Tm.subst,Tm.single]
lemma leaf_ren (l:LogC S) (y z:QuantC S) (ρ:Nat -> Nat):(leafBody B l y z).rename (Tm.liftRen ρ) = leafBody (B.rename ρ) (l.rename ρ) (y.rename ρ) (z.rename ρ):=by
  simp only [leafBody,at_propertyR,SF.evalRen,List.map_cons,List.map_nil,pred_ren,SpecC.ren_comp,LogC.ren_comp,QuantC.ren_comp,Tm.rename,Tm.liftRen,S_wpc_barendregt_geuvers_klop.Expr.liftRen]; rfl
include H
lemma leafFamily:L.Family (B.rel.probe.doubled.packetType (B.rel.probe.rawType B.type)) (leafBody B L.code Y.code Z.code):=by
  intro Δ δ e w hw mw
  rw [leaf_ren,leaf_inst]
  have eq:(B.rel.probe.doubled.packetType (B.rel.probe.rawType B.type)).rename e.idx = (B.rename e.idx).rel.probe.doubled.packetType ((B.rename e.idx).rel.probe.rawType (B.rename e.idx).type):=by
    simp only [PairC.packetType,DWrap.apply_ren,PairC.car_ren,ProbeC.rawType_ren]; rfl
  rw [eq] at hw
  have v:=predTyped (H.rename e) hw mw
  exact (H.rename e).at_propertyR_formula (Y.rename e) (Z.rename e) v.1 v.2
end Reader
end SpecC.Form
end
section
namespace SpecC
open PairC
variable {S:Type u} [ProbeSem S] (B:SpecC S)
namespace Graft
abbrev posG:Word 3:=(true,false,false,())
abbrev posR:Word 3:=(false,true,false,())
def arm (l:LogC S) (y z:QuantC S) (i:Word 3):=
  if i = posG then (B.rel.probe.doubled).rot.recBody l ((B.rel.probe.doubled).first.apply (B.rel.probe.rawType B.type)) (B.at_diagBody l y z 0)
  else if i = posR then Form.Reader.leafBody B l y z else l.bottom.rename Nat.succ
def param (l:LogC S) (y z:QuantC S):=
  (B.rel.probe.doubled).rot.tree l ((B.rel.probe.doubled).packetType (B.rel.probe.rawType B.type)) 3 (arm B l y z)
variable {B} {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} (H:B.Form L I J k p n g j h) (Y:L.Route j) (Z:L.Route h)
include H
lemma run:(Ty P Γ (param B L.code Y.code Z.code) (B.rel.probe.paramType B.type) /\ Moded γ (param B L.code Y.code Z.code) .data) /\ ∀ (i:Word 3) (w:Datum P Γ γ ((B.rel.probe.doubled).packetType (B.rel.probe.rawType B.type))),EquivF P Γ γ ((B.rel.probe.doubled).second.observe ((B.rel.probe.doubled).bpType (B.rel.probe.rawType B.type)) (param B L.code Y.code Z.code) ((B.rel.probe.doubled).rot.addr L.code ((B.rel.probe.doubled).packetType (B.rel.probe.rawType B.type)) w 3 i)) ((arm B L.code Y.code Z.code i).instantiate w):=by
  have hr:(B.rel.probe.doubled).rot.Form L _ _ _:=⟨(H.relFormed.probe.pairFormed).second,(H.relFormed.probe.pairFormed).first⟩
  apply hr.treeSpec ((H.relFormed.probe.pairFormed).first.sorted ((H.relFormed.probe.pairFormed).sorted (H.relFormed.probe.raw_sorted H.type_sorted))) ((H.relFormed.probe.pairFormed).first.mode ((H.relFormed.probe.pairFormed).mode (H.relFormed.probe.raw_mode H.type_mode)))
  intro i
  unfold arm
  split
  . exact hr.recBody_family ((H.relFormed.probe.pairFormed).first.sorted (H.relFormed.probe.raw_sorted H.type_sorted)) ((H.relFormed.probe.pairFormed).first.mode (H.relFormed.probe.raw_mode H.type_mode)) (H.at_diagBody_family Y Z 0)
  split
  . exact Form.Reader.leafFamily H Y Z
  . exact .constant L.bottom_formula
lemma readR (q r:Datum P Γ γ B.predType):EquivF P Γ γ ((B.rel.probe.doubled).second.observe ((B.rel.probe.doubled).bpType (B.rel.probe.rawType B.type)) (param B L.code Y.code Z.code) ((B.rel.probe.doubled).packetKey B.rel.chan.predicate L.code posR (B.rel.probe.rawType B.type) q r)) (B.at_propertyR L.code Y.code Z.code (Form.Reader.pred B L.code ((B.rel.probe.doubled).packet B.rel.chan.predicate L.code (B.rel.probe.rawType B.type) q r))):=by
  have p:=(H.relFormed.probe.pairFormed).packetSpec H.relFormed.chan.predicate (H.relFormed.probe.raw_sorted H.type_sorted) (H.relFormed.probe.raw_mode H.type_mode) q r
  have e:=(run H Y Z).2 posR ⟨_,p.1⟩
  simp only [arm,if_neg (by decide:posR ≠ posG),ite_true,Form.Reader.leaf_inst] at e
  exact e
lemma readG (q:Datum P Γ γ B.predType):EquivF P Γ γ (((B.rel.rotatedQuery L.code 0 B.type (param B L.code Y.code Z.code)).instantiate q)) (B.at_propertyG L.code Y.code Z.code q):=by
  have hr:(B.rel.probe.doubled).rot.Form L _ _ _:=⟨(H.relFormed.probe.pairFormed).second,(H.relFormed.probe.pairFormed).first⟩
  have v:=H.relFormed.chan.predicate.reencode_typed (H.relFormed.probe.pairFormed).first (H.relFormed.probe.raw_sorted H.type_sorted) (H.relFormed.probe.raw_mode H.type_mode) q.2.1 q.2.2
  have w:=hr.emb_typed ((H.relFormed.probe.pairFormed).first.sorted (H.relFormed.probe.raw_sorted H.type_sorted)) ((H.relFormed.probe.pairFormed).first.mode (H.relFormed.probe.raw_mode H.type_mode)) false v.1 v.2
  have e:=(run H Y Z).2 posG ⟨_,w⟩
  simp only [arm,ite_true,PairC.recBody_instantiate] at e
  have fam:=H.at_diagBody_family Y Z 0
  have rr0:=hr.emb_recovery ((H.relFormed.probe.pairFormed).first.sorted (H.relFormed.probe.raw_sorted H.type_sorted)) ((H.relFormed.probe.pairFormed).first.mode (H.relFormed.probe.raw_mode H.type_mode)) false v.1 v.2 fam
  have b:=H.roundPred_typed q.2.1 q.2.2
  have rr:=H.at_property_respect Y Z 0 b.1 b.2 q.2.1 q.2.2 (H.roundPred_compare Y q.2.1 q.2.2)
  simp only [at_diagBody,Tm.compose_instantiate,DWrap.reencodeBody_instantiate,at_property,at_propertyBody,SF.bodyOpen,List.map_cons,List.map_nil] at rr0
  rw [RelC.rotatedQuery,PairC.askOpen]
  exact EquivF.trans (EquivF.trans e rr0) rr
end Graft
end SpecC
end
section
namespace RelC
universe u
variable {S:Type u} (R:RelC S)
def packetSB (L:LogC S) (_KY KP:QuantC S) (A m v a:Tm S):=
  let D:=R.probe.doubled
  let T:=R.probe.rawType A
  D.second.observe (D.bpType T) m (D.packetKey R.chan.predicate L SpecC.Graft.posR T (R.part L A m v) (R.envAnchor L KP A m a))
lemma packetSB_sub (L:LogC S) (Y K:QuantC S) (A m v a:Tm S) (σ:SubEnv S):
    (R.packetSB L Y K A m v a).subst σ = (R.subst σ).packetSB (L.subst σ) (Y.subst σ) (K.subst σ) (A.subst σ) (m.subst σ) (v.subst σ) (a.subst σ):=by
  simp only [packetSB,DWrap.argSub,Bool.not_true,Bool.false_eq_true,ite_false,DWrap.observe_sub,PairC.bpType_sub,PairC.packetKey,PairC.addr,PairC.emb_sub,PairC.layer,PairC.packet,PairC.reader,PairC.tree_sub,DWrap.evalCallback_sub,apply_ite (Tm.subst σ),part_sub,envAnchor,ChanC.classPred_sub,baseTy_sub,rotatedQuery_sub,PairC.packetType,DWrap.apply_sub,PairC.car_sub,ProbeC.rawType_sub]
  rfl
namespace Form
open PairC
variable {R} {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} (H:R.Form L I J k p n g j h) (KY:L.Route j) (KP:L.Route h)
variable (A:PairC.Datum P Γ γ (.sort R.probe.seed)) (v:PairC.Datum P Γ γ R.probe.car) (a:PairC.Datum P Γ γ (R.chan.logTy (R.baseTy A)))
include H
lemma packetSB_formula (m:PairC.Datum P Γ γ (R.probe.paramType A)):
    L.Fml (R.packetSB L.code KY.code KP.code A m v a):=by
  have q:=H.part_typed A.2.1 A.2.2 m.2.1 m.2.2 v.2.1 v.2.2
  have r:=H.envTyped KP A.2.1 A.2.2 m.2.1 m.2.2 a.2.1 a.2.2
  let D:=R.probe.doubled
  have d:=H.probe.pairFormed
  have hr:D.rot.Form L _ _ _:=⟨d.second,d.first⟩
  have ht:=H.probe.raw_sorted A.2.1
  have mt:=H.probe.raw_mode A.2.2
  have w:=(d.packetSpec H.chan.predicate ht mt ⟨_,q⟩ ⟨_,r⟩).1
  exact (d.second.sound (d.bp_sorted ht) (d.bp_mode mt)).2 _ _ m.2.1 m.2.2 (hr.addrOK (d.first.sorted (d.sorted ht)) (d.first.mode (d.mode mt)) ⟨_,w⟩ 3 SpecC.Graft.posR)
end Form
end RelC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace RelC
variable (R:RelC S)
inductive Packet:Nat -> Type where
  | slot (j:Nat):Packet 0
  | car:Packet 0
  | project (w:Packet 0):Packet 0
  | test (a m v y:Packet 0):Packet 0
  | build (b:Packet 1):Packet 0
  | evalAt (t i y:Packet 0):Packet 0
  | pred (a:Packet 0) (b:Packet 1):Packet 0
  | access (a w:Packet 0) (b:Packet 1):Packet 0
  | uniform (b:Packet 2):Packet 0
  | bind {n} (capture:Nat -> Packet 0) (b:Packet n):Packet (n+1)
namespace Packet
def interp {n} (t:Packet n) (e:Frame S):Tm S:=match t with
  | .slot j => e.slot j
  | .car => e.r.probe.car
  | .project w => e.r.probe.lifting.project (w.interp e)
  | .test a m v y => e.r.packetSB e.l e.y e.p (a.interp e) (m.interp e) (v.interp e) (y.interp e)
  | .build b => e.r.logical.build e.r.probe.car (b.interp e)
  | .evalAt t i y => e.r.chan.eval (t.interp e) (i.interp e) (y.interp e)
  | .pred a b => e.r.chan.pred (e.r.baseTy (a.interp e)) (b.interp e)
  | .access a w b => e.r.probe.doubled.access2 e.r.predicate e.l (e.r.probe.rawType (a.interp e)) (w.interp e) (b.interp e)
  | .uniform b => e.r.probe.uniform (b.interp e)
  | .bind c b => b.interp (e.bind fun j => (c j).interp e)
def up {α:Type _} (f:α -> α) (a:α):Nat -> α
  | 0 => a
  | n+1 => up f (f a) n
lemma fusion {n} (t:Packet n) (e:Frame S) (σ:SubEnv S):
    (t.interp e).subst (up Tm.liftSub σ n) = t.interp (e.sub σ):=by
  induction t generalizing e σ with
  | bind c b hc hb => simp only [interp,up,hb,Frame.bind_sub,← hc]
  | _ => simp_all only [interp,up,Frame.sub,ProbeC.car_sub,PosWrap.project_sub,
      packetSB_sub,DWrap.build_sub,ite_true,ChanC.eval_sub,ChanC.pred_sub,baseTy_sub,PairC.access2_sub,
      ProbeC.rawType_sub,ProbeC.uniform_sub,DWrap.argSub,
      ProbeC.doubled,PairC.subst,RelC.subst,ProbeC.subst] <;> rfl
lemma liftVars (ρ:Nat -> Nat) (n:Nat):up Tm.liftSub ((@Tm.var S) ∘ ρ) n =
    Tm.var ∘ up Tm.liftRen ρ n:=by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
    have h:Tm.liftSub ((@Tm.var S) ∘ ρ) = Tm.var ∘ Tm.liftRen ρ:=by funext j; cases j <;> rfl
    simp only [up,h,ih]
lemma renameLaw {n} (t:Packet n) (e:Frame S) (ρ:Nat -> Nat):
    (t.interp e).rename (up Tm.liftRen ρ n) = t.interp (e.ren ρ):=by
  simpa only [Frame.vars,liftVars,← Tm.sub_ren,Tm.sub_var] using t.fusion e (Tm.var ∘ ρ)
lemma opening (c:Nat -> Packet 0) (b:Packet 0) (e:Frame S) (a:Tm S):
    ((bind c b).interp e).instantiate a = b.interp { e with slot:=fun j => Nat.casesOn j a (fun k => (c k).interp e) }:=by
  exact (b.fusion _ (Tm.single a)).trans (congrArg b.interp (e.plug _ a))
def args {α} (a b c d:α):Nat -> α
  | 0 => a | 1 => b | 2 => c | _ => d
abbrev v:=slot
def lb (a m y:Packet 0):=bind (args a m y y) (test (v 1) (v 2) (v 0) (v 3))
def lt (a m y:Packet 0):=build (lb a m y)
abbrev ev:=evalAt (v 4) (v 3) (lt (v 1) (v 2) (v 0))
def evalBody (a m i:Packet 0):=bind (args a m i car) ev
def predT (a m i:Packet 0):=pred a (evalBody a m i)
def mapT (a i:Packet 0):=bind (args a i i i) (predT (v 1) (v 0) (v 2))
def recT (a i w:Packet 0):=access a w (mapT a i)
def recBody (a i:Packet 0):=bind (args a i i i) (recT (v 1) (v 2) (v 0))
def probeT (i:Packet 0):=uniform (bind (fun _ => i) (recBody (.project (v 0)) (v 1)))
end Packet
open Packet
def packetLift (L:LogC S) (KY KP:QuantC S) (A m a:Tm S):=
  (lt (v 0) (v 1) (v 2)).interp ⟨R,L,KY,KP,args A m a a⟩
lemma packetLift_sub (L:LogC S) (KY KP:QuantC S) (A m a:Tm S) (σ:SubEnv S):
    (R.packetLift L KY KP A m a).subst σ = (R.subst σ).packetLift (L.subst σ) (KY.subst σ) (KP.subst σ) (A.subst σ) (m.subst σ) (a.subst σ):=
  fusion (lt (v 0) (v 1) (v 2)) ⟨R,L,KY,KP,args A m a a⟩ σ
def packetPredLift (L:LogC S) (KY KP:QuantC S) (A m i:Tm S):=
  (predT (v 0) (v 1) (v 2)).interp ⟨R,L,KY,KP,args A m i i⟩
def packetPredLiftMap (L:LogC S) (KY KP:QuantC S) (A i:Tm S):=
  (mapT (v 0) (v 1)).interp ⟨R,L,KY,KP,args A i i i⟩
def packetReadProbe (L:LogC S) (KY KP:QuantC S) (i:Tm S):=
  (probeT (v 0)).interp ⟨R,L,KY,KP,args i i i i⟩
lemma packetReadProbe_ren (L:LogC S) (KY KP:QuantC S) (i:Tm S) (ρ:Nat -> Nat):
    (R.packetReadProbe L KY KP i).rename ρ = (R.rename ρ).packetReadProbe (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (i.rename ρ):=
  renameLaw (probeT (v 0)) ⟨R,L,KY,KP,args i i i i⟩ ρ
lemma packetReadProbe_sub (L:LogC S) (KY KP:QuantC S) (i:Tm S) (σ:SubEnv S):
    (R.packetReadProbe L KY KP i).subst σ = (R.subst σ).packetReadProbe (L.subst σ) (KY.subst σ) (KP.subst σ) (i.subst σ):=
  fusion (probeT (v 0)) ⟨R,L,KY,KP,args i i i i⟩ σ
lemma packetPredLiftMap_instantiate (L:LogC S) (KY KP:QuantC S) (A i m:Tm S):
    (R.packetPredLiftMap L KY KP A i).instantiate m = R.packetPredLift L KY KP A m i:=
  opening (args (v 0) (v 1) (v 1) (v 1)) (predT (v 1) (v 0) (v 2)) ⟨R,L,KY,KP,args A i i i⟩ m
end RelC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace RelC
variable (R:RelC S)
namespace Packet
structure World (S:Type u) where
  {P:Specification S}
  {Γ:Ctx S}
  {γ:Modes}
  {C:ProfileSet S}
  {I J k p n g j h:Set S}
  {R:RelC S}
  {L:Setup P Γ γ C}
  H:R.Form L I J k p n g j h
  Y:L.Route j
  Z:L.Route h
variable (w:World S)
abbrev World.fr (a:SubEnv S):Frame S:=⟨w.R,w.L.code,w.Y.code,w.Z.code,a⟩
abbrev World.future (e:Emb w.P w.Γ w.γ Δ δ):World S:=⟨w.H.rename e,w.Y.rename e,w.Z.rename e⟩
inductive Role where | seed | param | argument | subject | query | single | result
open Role
def Role.ty (R:RelC S) (A:Tm S):Role -> Tm S
  | seed => .sort R.probe.seed | param => R.probe.paramType A | argument => R.chan.logTy (R.baseTy A)
  | subject => R.probe.car | query => R.chan.predTy R.probe.car | single => R.probe.singleType A
  | result => R.chan.predTy (R.baseTy A)
lemma Role.natural (k:Role) (A:Tm S) (ρ:Nat -> Nat):(k.ty R A).rename ρ = k.ty (R.rename ρ) (A.rename ρ):=by
  cases k <;> simp only [Role.ty,ProbeC.paramType_ren,ChanC.logTy_ren,baseTy_ren,
    ProbeC.car_ren,ChanC.predTy_ren,ProbeC.singleType_ren,chan_ren] <;> rfl
abbrev Box (A:Tm S) (k:Role):=PairC.Datum w.P w.Γ w.γ (k.ty w.R A)
def weak {A k} (x:Box w A k) (e:Emb w.P w.Γ w.γ Δ δ):Box (w.future e) (A.rename e.idx) k:=
  ⟨_,k.natural _ _ _ ▸ e.typing x.2.1,e.moded x.2.2⟩
lemma family (A:Tm S) (k:Role) (c:Nat -> Packet 0) (b:Packet 0) (a:SubEnv S)
    (body:∀ {Δ δ} (e:Emb w.P w.Γ w.γ Δ δ) (x:Box (w.future e) (A.rename e.idx) k),
      (w.future e).L.Fml (b.interp ((w.future e).fr (fun j => Nat.casesOn j x.val (fun i => (c i).interp ((w.fr a).ren e.idx)))))):
    w.L.Family (k.ty w.R A) ((bind c b).interp (w.fr a)):=by
  intro Δ δ e x hx mx
  have ren:=renameLaw (bind c b) (w.fr a) e.idx
  simp only [up] at ren
  rw [ren,opening]
  exact body e ⟨x,k.natural _ _ _ ▸ hx,mx⟩
variable {w}
abbrev Seed (w:World S):=PairC.Datum w.P w.Γ w.γ (.sort w.R.probe.seed)
variable (w) (A:Seed w)
abbrev liftBody (m:Box w A param) (y:Box w A argument):=
  family w A subject (args (v 0) (v 1) (v 2) (v 2)) (test (v 1) (v 2) (v 0) (v 3)) (args A.val m.val y.val y.val)
    (fun e x => (w.future e).H.packetSB_formula (w.Y.rename e) (w.Z.rename e) (weak w (k:=seed) (A:=A.val) A e) x (weak w y e) (weak w m e))
abbrev liftOK (m:Box w A param) (y:Box w A argument):=
  (w.H.chan.logical.sound w.H.probe.carSort w.H.probe.carMode).1 _ (liftBody w A m y)
abbrev evalBodyOK (m:Box w A param) (i:Box w A query):=
  family w A argument (args (v 0) (v 1) (v 2) car) ev (args A.val m.val i.val i.val) fun e y => by
    let u:=w.future e
    have hl:=liftOK u (weak w (k:=seed) (A:=A.val) A e) (weak w m e) y
    let q:=weak w i e
    exact u.H.chan.eval_formula u.H.probe.carSort u.H.probe.carMode q.2.1 q.2.2 hl.1 hl.2
lemma predOK (m:Box w A param) (i:Box w A query):
    let f:=w.R.packetPredLift w.L.code w.Y.code w.Z.code A m i
    Ty w.P w.Γ f (result.ty w.R A) /\ Moded w.γ f .data:=by
  obtain ⟨s,hs⟩:=w.H.probe.funTriple.domain.1
  exact w.H.chan.pred_typed (w.H.base_sorted A.2.1) (w.H.base_mode A.2.2) (evalBodyOK w A m i) (w.H.probe.raw_sorted A.2.1 s hs)
lemma mapOK (i:Box w A query):DataMap w.P w.Γ w.γ (param.ty w.R A) (result.ty w.R A)
    (w.R.packetPredLiftMap w.L.code w.Y.code w.Z.code A i):=by
  obtain ⟨s,hs⟩:=w.H.probe.funTriple.domain.1
  let ht:=w.H.probe.param_sorted A.2.1 s hs
  let e:=Emb.cons (γ:=w.γ) ht .data
  let m:Box (w.future e) (A.val.rename e.idx) param:=⟨_,param.natural _ _ _ ▸ Ty.var ht,.var 0⟩
  have p:=predOK (w.future e) (weak w (k:=seed) (A:=A.val) A e) m (weak w i e)
  exact ⟨(result.natural _ _ _).symm ▸ p.1,p.2⟩
abbrev readOK (i:Box w A query) (x:Box w A single):=
  PairC.Read.typed w.H.probe.pairFormed w.H.chan.predicate (w.H.probe.raw_sorted A.2.1) (w.H.probe.raw_mode A.2.2)
    .cont x (mapOK w A i) w.H.probe.funTriple.domain.1
abbrev slots (x A i:Tm S) (j:Nat):Tm S:=Nat.casesOn j x (args A i i i)
abbrev Sorted (b:Packet 0):=∀ (u:World S) (A:Seed u) (i:Box u A query) (x:Box u A single),
  u.L.Fml (b.interp (u.fr (slots x A i)))
abbrev abstraction (b:Packet 0) (a i:Packet 0):=bind (args a i i i) b
lemma captured (a i:Packet 0) (f:Frame S):
    (fun j => (args a i i i j).interp f) = args (a.interp f) (i.interp f) (i.interp f) (i.interp f):=by
  funext j; cases j with | zero => rfl | succ j => cases j with | zero => rfl | succ j => cases j <;> rfl
lemma abstraction_eq (b a i) (f:Frame S):(abstraction b a i).interp f =
    b.interp (f.bind (args (a.interp f) (i.interp f) (i.interp f) (i.interp f))):=by
  simp only [interp,captured]
lemma abstraction_open (b a i) (f:Frame S) (x:Tm S):((abstraction b a i).interp f).instantiate x =
    b.interp { f with slot:=slots x (a.interp f) (i.interp f) }:=by
  rw [abstraction,opening,captured]
abbrev compile (b:Packet 0):=uniform (bind (fun _ => v 0) (abstraction b (.project (v 0)) (v 1)))
variable {b:Packet 0} (hb:Sorted (S:=S) b)
include hb
lemma abstractOK (i:Box w A query):w.L.Family (single.ty w.R A)
    ((abstraction b (v 0) (v 1)).interp (w.fr (args A.val i.val i.val i.val))):=
  family w A single _ _ _ fun e x => by
    rw [captured]; exact hb (w.future e) (weak w (k:=seed) (A:=A.val) A e) (weak w i e) x
lemma uniformOK (i:PairC.Datum w.P w.Γ w.γ (w.R.chan.predTy w.R.probe.car)):
    let t:=(compile b).interp (w.fr (fun _ => i.val))
    Ty w.P w.Γ t w.R.probe.car /\ Moded w.γ t .data:=by
  obtain ⟨s,hs⟩:=w.H.probe.mainTriple.domain.1
  let h:=w.H.probe.domain_sorted s hs
  let e:=Emb.cons (γ:=w.γ) h .data
  let A':Seed (w.future e):=⟨_,w.H.probe.raised_project h,(w.future e).H.probe.project_mode (.var 0)⟩
  apply w.H.probe.uniform_typed h
  have ok:=abstractOK (w.future e) A' hb (weak w (A:=i.val) (k:=query) i e)
  rw [abstraction_eq] at ok
  change (w.future e).L.Family _ ((abstraction b _ _).interp _)
  rw [abstraction_eq]; exact ok
omit hb in
lemma openUnder {n} (b:Packet n) (f:Frame S) (c:SubEnv S) (a:Tm S):
    (b.interp (f.bind c)).subst (up Tm.liftSub (Tm.single a) n) = b.interp { f with slot:=fun j => Nat.casesOn j a c }:=
  (b.fusion _ _).trans (congrArg b.interp (f.plug c a))
lemma uniformBeta (i:Box w A query) (x:Box w A single):EquivF w.P w.Γ w.γ
    (w.R.probe.observe A ((compile b).interp (w.fr (fun _ => i.val))) x) (b.interp (w.fr (slots x A i))):=by
  let d:=w.H.probe
  let z:=w.R.probe.lifting.inject A
  let A':Seed w:=⟨_,d.project_typed ((d.lifting.typed d.seed_sorted).1 _ A.2.1),d.project_mode (d.lifting.modes.2.1 _ A.2.2)⟩
  have cv:Converts A'.val A.val:=(w.R.probe.lifting.cancel A).converts
  obtain ⟨s,hs⟩:=d.funTriple.domain.1
  let x':Box w A' single:=⟨x.val,x.2.1.conversion (d.single_sorted A'.2.1 s hs) (.symm _ _ (w.R.probe.singleType_converts cv)),x.2.2⟩
  have f:=hb w A i x
  have f':=hb w A' i x'
  have hv:=uniformOK w hb i
  let body:=abstraction b (.project (Packet.v 0)) (Packet.v 1)
  have spec:=openUnder body (w.fr (fun _ => i.val)) (fun _ => i.val) z
  simp only [up] at spec
  have fam:=abstractOK w A' hb i
  rw [abstraction_eq] at fam
  have fam':w.L.Family (w.R.probe.singleType A') (body.interp (w.fr (fun j => Nat.casesOn j z (fun _ => i.val)))):=by
    rw [show body = abstraction b _ _ from rfl,abstraction_eq]; exact fam
  have step:EquivF _ _ _ (w.R.probe.observe A ((compile b).interp (w.fr (fun _ => i.val))) x)
      (((body.interp ((w.fr (fun _ => i.val)).bind (fun _ => i.val))).subst (Tm.liftSub (Tm.single z))).instantiate x):=d.uniform_evaluation A.2.1 A.2.2 hv.1 hv.2 (spec.symm ▸ fam') x.2.1 x.2.2
  rw [spec,show body = abstraction b _ _ from rfl,abstraction_open] at step
  let frame:=(w.fr (slots x.val A.val i.val)).ren Nat.succ
  let code:=b.interp {frame with slot:=slots (x.val.rename Nat.succ) (.var 0) (i.val.rename Nat.succ)}
  have swap:=cv.instantiate_right code
  have op (a:Tm S):code.instantiate a = b.interp (w.fr (slots x.val a i.val)):=by
    apply (b.fusion _ (Tm.single a)).trans
    apply congrArg b.interp
    simp only [frame,Frame.ren,Frame.sub,instRaise,LogC.instRaise,QuantC.instRaise]
    congr 1; funext j; cases j with
    | zero => exact Tm.sub_lift_single _ _
    | succ j => cases j with
      | zero => rfl
      | succ j => cases j with
        | zero => exact Tm.sub_lift_single _ _
        | succ j => cases j <;> exact Tm.sub_lift_single _ _
  obtain ⟨t,ht⟩:=w.L.triple.codomain.1
  exact EquivF.trans step
    (EquivF.of_conversion (f'.1 t ht) (f.1 t ht) (op _ ▸ op _ ▸ swap))
omit hb in
lemma continuation:Sorted (S:=S) (recT (v 1) (v 2) (v 0)):=fun w A i x => readOK w A i x
end Packet
end RelC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace RelC
variable (R:RelC S)
open Packet
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {R:RelC S}
    (H:R.Form L I J k p n g j h)
include H
variable (Y:L.Route j) (Z:L.Route h)
lemma packetLift_typed {A m a:Tm S}
    (hA:Ty P Γ A (.sort R.probe.seed)) (mA:Moded γ A .data)
    (hm:Ty P Γ m (R.probe.paramType A)) (mm:Moded γ m .data)
    (ha:Ty P Γ a (R.chan.logTy (R.baseTy A))) (ma:Moded γ a .data):
    Ty P Γ (R.packetLift L.code Y.code Z.code A m a) (R.chan.logTy R.probe.car) /\
      Moded γ (R.packetLift L.code Y.code Z.code A m a) .data:=
  liftOK ((World.mk H Y Z)) ⟨_,hA,mA⟩ ⟨_,hm,mm⟩ ⟨_,ha,ma⟩
lemma packetReadProbe_typed {i:Tm S}
    (hi:Ty P Γ i (R.chan.predTy R.probe.car)) (mi:Moded γ i .data):
    Ty P Γ (R.packetReadProbe L.code Y.code Z.code i) R.probe.car /\
      Moded γ (R.packetReadProbe L.code Y.code Z.code i) .data:=uniformOK ((World.mk H Y Z)) continuation ⟨_,hi,mi⟩
lemma liftBeta (A:Seed ((World.mk H Y Z))) (m:Box ((World.mk H Y Z)) A .param) (a:Box ((World.mk H Y Z)) A .argument) (v:Box ((World.mk H Y Z)) A .subject):
    EquivF P Γ γ (R.logical.observe R.probe.car (R.packetLift L.code Y.code Z.code A m a) v)
      (R.packetSB L.code Y.code Z.code A m v a):=by
  have z:=H.chan.logical.cancellation H.probe.carSort H.probe.carMode (Packet.liftBody ((World.mk H Y Z)) A m a) v.2
  simp only [DWrap.cancelFormula,ite_true,opening] at z
  exact z
lemma queryBeta (A:Seed ((World.mk H Y Z))) (m:Box ((World.mk H Y Z)) A .param) (i:Box ((World.mk H Y Z)) A .query) (y:Box ((World.mk H Y Z)) A .argument):
    EquivF P Γ γ (R.diamond L.code A m (R.packetReadProbe L.code Y.code Z.code i) y)
      (R.chan.eval R.probe.car i (R.packetLift L.code Y.code Z.code A m (R.chan.round (R.baseTy A) y))):=by
  let w:Box ((World.mk H Y Z)) A .single:=⟨_,H.bundle_typed A.2.1 A.2.2 m.2.1 m.2.2 y.2.1 y.2.2⟩
  have hu:=uniformBeta ((World.mk H Y Z)) A continuation i w
  have hc:=H.chan.toRaw_typed (H.base_sorted A.2.1) (H.base_mode A.2.2) y.2.1 y.2.2
  obtain ⟨s,hs⟩:=H.probe.funTriple.domain.1
  have ha:=PairC.Read.beta H.probe.pairFormed H.chan.predicate (H.probe.raw_sorted A.2.1) (H.probe.raw_mode A.2.2) .cont (m,⟨_,hc⟩) (mapOK ((World.mk H Y Z)) A i) H.probe.funTriple.domain.1
  have hp:=H.chan.pred_evaluation (H.base_sorted A.2.1) (H.base_mode A.2.2) (evalBodyOK ((World.mk H Y Z)) A m i) (H.probe.raw_sorted A.2.1 s hs) y.2.1 y.2.2
  simp only [PairC.Read.answer,packetPredLiftMap_instantiate] at ha
  rw [opening] at hp
  exact hu.trans (ha.trans hp)
end Form
end RelC
end
section
variable {S:Type u}
abbrev packetSem:ProbeSem S:=⟨RelC.packetReadProbe,RelC.packetReadProbe_ren,RelC.packetReadProbe_sub,RelC.Form.packetReadProbe_typed⟩
local instance:ProbeSem S:=packetSem
namespace SpecC.Graft
open PairC
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S} (H:B.Form L I J k p n g j h) (Y:L.Route j) (Z:L.Route h)
include H
lemma packetCut (v:Datum P Γ γ (B.rel).probe.car) (a:Datum P Γ γ B.yType):EquivF P Γ γ ((B.rel).logical.observe (B.rel).probe.car ((B.rel.packetLift L.code Y.code Z.code B.type (param B L.code Y.code Z.code)) a) v) (B.at_propertyR L.code Y.code Z.code (Form.Reader.pred B L.code ((B.rel.probe.doubled).packet B.rel.chan.predicate L.code (B.rel.probe.rawType B.type) ((B.rel.part L.code B.type (param B L.code Y.code Z.code)) v) ((B.rel.envAnchor L.code Z.code B.type (param B L.code Y.code Z.code)) a)))):=by
  have m:=(run H Y Z).1
  have ha:Ty P Γ a ((B.rel).chan.logTy B.baseTy):=H.shape ▸ a.2.1
  let hr:=H.relFormed
  have q:=hr.part_typed H.type_sorted H.type_mode m.1 m.2 v.2.1 v.2.2
  have r:=hr.envTyped Z H.type_sorted H.type_mode m.1 m.2 ha a.2.2
  exact EquivF.trans (hr.liftBeta Y Z ⟨_,H.type_sorted,H.type_mode⟩ ⟨_,m⟩ ⟨_,ha,a.2.2⟩ v) (readR H Y Z ⟨_,q⟩ ⟨_,r⟩)
lemma packetProbeCut (i:Datum P Γ γ ((B.rel).chan.predTy (B.rel).probe.car)) (a:Datum P Γ γ B.yType):EquivF P Γ γ ((B.rel).diamond L.code B.type (param B L.code Y.code Z.code) (ProbeSem.act (B.rel) L.code Y.code Z.code i) a) ((B.rel).chan.eval (B.rel).probe.car i ((B.rel.packetLift L.code Y.code Z.code B.type (param B L.code Y.code Z.code)) ((B.rel).chan.round B.baseTy a))):=by
  have m:=(run H Y Z).1
  have ha:Ty P Γ a ((B.rel).chan.logTy B.baseTy):=H.shape ▸ a.2.1
  exact H.relFormed.queryBeta Y Z ⟨_,H.type_sorted,H.type_mode⟩ ⟨_,m⟩ i ⟨_,ha,a.2.2⟩
end SpecC.Graft
end
section
namespace GraftQ
universe u
variable {S:Type u} [Qsem:ProbeSem S] {P:Specification S} {Γ:Ctx S} {γ:Modes}
    {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (Y:L.Route j)
    (Z:L.Route h)
abbrev Point (P:Specification S) (Γ:Ctx S) (γ:Modes) (T:Tm S):=
  {t:Tm S // Ty P Γ t T /\ Moded γ t .data}
end GraftQ
end
section
namespace SpecC
universe u
variable {S:Type u} [Qsem:ProbeSem S] (B:SpecC S)
namespace SF
abbrev singletonStep:F S 2:=.ae (.var 0) (.var 1)
end SF
def graftQ_singletonBody (L:LogC S) (Y Z:QuantC S) (y:Tm S):=SF.body B L Y Z [y] SF.singletonStep
def graftQ_singletonPred (L:LogC S) (Y Z:QuantC S) (y:Tm S):=SF.eval B L Y Z [y] (.basePred SF.singletonStep)
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (Y:L.Route j) (Z:L.Route h)
include H
lemma graftQ_observe_round {y i:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data)
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data):
    EquivF P Γ γ (B.obs.at_observe L.code Y.code Z.code i (B.round y))
      (B.obs.at_observe L.code Y.code Z.code i y):=by
  have hp:=Qsem.typed H.relFormed Y Z hi mi
  exact H.outer_recover_round hy my (H.obs.inner.recBody_family
    (H.relFormed.probe.raw.sorted H.relFormed.probe.carSort)
    (H.relFormed.probe.raw.mode H.relFormed.probe.carMode)
    (H.relFormed.probe.raw.contraCallback_family H.relFormed.probe.carSort
      H.relFormed.probe.carMode hp.1 hp.2))
lemma graftQ_ae_round {y:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    Prov P Γ γ (B.obs.at_ae L.code Y.code Z.code (B.round y) y):=by
  have hr:=H.round_typed hy my
  apply H.obs.at_ae_intro Y Z hr.1 hr.2 hy my (H.bitInner_round hy my) (H.bitOuter_round hy my)
  apply H.obs.at_compare_intro Y Z hr.1 hr.2 hy my
  intro Δ δ e i hi mi
  rw [round_ren]
  exact (H.rename e).graftQ_observe_round (Y.rename e) (Z.rename e)
    (by simpa only [yType_ren] using e.typing hy) (e.moded my) hi mi
variable {y z a b c:Tm S}
lemma graftQ_singletonFamily (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    L.Family B.yType (B.graftQ_singletonBody L.code Y.code Z.code y):=
  SF.B1 (SF.sae SF.v0 SF.v1) (SF.World.mk H Y Z) hy my
lemma graftQ_singletonTyped (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    Ty P Γ ((B.graftQ_singletonPred L.code Y.code Z.code) y) B.predType /\ Moded γ ((B.graftQ_singletonPred L.code Y.code Z.code) y) .data:=by
  obtain ⟨s,hs⟩:=H.relFormed.probe.funTriple.domain.1
  exact H.relFormed.chan.pred_typed H.base_sorted H.base_mode (H.shape ▸ H.graftQ_singletonFamily Y Z hy my) (H.relFormed.probe.raw_sorted H.type_sorted s hs)
lemma graftQ_aePivot (ha:Ty P Γ a B.yType) (ma:Moded γ a .data) (hb:Ty P Γ b B.yType) (mb:Moded γ b .data) (hc:Ty P Γ c B.yType) (mc:Moded γ c .data) (hac:Prov P Γ γ ((B.obs.at_ae L.code Y.code Z.code) a c)):EquivF P Γ γ ((B.obs.at_ae L.code Y.code Z.code) a b) ((B.obs.at_ae L.code Y.code Z.code) b c):=by
  have f:=H.obs.at_ae_formula Y Z ha ma hb mb
  have g':=H.obs.at_ae_formula Y Z hb mb hc mc
  apply L.equivalent_of_iff f g'
  apply L.conj_intro (L.imp_formula f g') (L.imp_formula g' f)
  all_goals
    apply L.imp_intro_future <;> first | assumption | skip
    intro Δ δ e hp
    have ac:=hac.rename e
    rw [ObsC.at_ae_ren] at hp ac ⊢
    have A:=y_typed_ren (B:=B) e ha
    have B':=y_typed_ren (B:=B) e hb
    have C':=y_typed_ren (B:=B) e hc
  . exact (H.rename e).obs.at_ae_trans (Y.rename e) (Z.rename e) B' (e.moded mb) A (e.moded ma) C' (e.moded mc) ((H.rename e).obs.at_ae_symm (Y.rename e) (Z.rename e) A (e.moded ma) B' (e.moded mb) hp) ac
  . exact (H.rename e).obs.at_ae_trans (Y.rename e) (Z.rename e) A (e.moded ma) C' (e.moded mc) B' (e.moded mb) ac ((H.rename e).obs.at_ae_symm (Y.rename e) (Z.rename e) B' (e.moded mb) C' (e.moded mc) hp)
lemma graftQ_readRounded {f:Tm S} (ff:L.Fml f) (hy:Ty P Γ y B.yType) (my:Moded γ y .data)
    (hz:Ty P Γ z B.yType) (mz:Moded γ z .data) (beta:EquivF P Γ γ f ((B.obs.at_ae L.code Y.code Z.code) (B.round z) y)):EquivF P Γ γ f ((B.obs.at_ae L.code Y.code Z.code) y z):=by
  have hr:=H.round_typed hz mz
  exact EquivF.trans beta (H.graftQ_aePivot Y Z hr.1 hr.2 hy my hz mz (H.graftQ_ae_round Y Z hz mz))
lemma graftQ_singletonRead (hy:Ty P Γ y B.yType) (my:Moded γ y .data) (hz:Ty P Γ z B.yType) (mz:Moded γ z .data):EquivF P Γ γ (B.ev ((B.graftQ_singletonPred L.code Y.code Z.code) y) z) ((B.obs.at_ae L.code Y.code Z.code) y z):=by
  obtain ⟨s,hs⟩:=H.relFormed.probe.funTriple.domain.1
  have beta:=H.relFormed.chan.pred_evaluation H.base_sorted H.base_mode (H.shape ▸ H.graftQ_singletonFamily Y Z hy my) (H.relFormed.probe.raw_sorted H.type_sorted s hs) (H.shape ▸ hz) mz
  simp only [graftQ_singletonBody,SF.bodyOpen] at beta
  have ht:=H.graftQ_singletonTyped Y Z hy my
  exact H.graftQ_readRounded Y Z (H.ev_formula ht.1 ht.2 hz mz) hy my hz mz beta
end Form
end SpecC
end
section
namespace SpecC
universe u
variable {S:Type u} [Qsem:ProbeSem S] {P:Specification S}
variable (B:SpecC S)
namespace SF
variable {ks:List K} {J:Judg S}
lemma cY {b:F S (ks.length+1)} (c:Clause (.y::ks) b J):Clause ks (.allY b) (piJ .y J):=by
  refine ⟨sallY c.formed,?_,?_⟩
  . intro w a d h x hx mx
    obtain ⟨s,hs⟩:=w.Y.triple.domain.1
    apply c.use w (a:=((w.fr a).push x).slot) ⟨⟨hx,mx⟩,d⟩
    have z:=w.L.all_elim_family w.Y w.H.y_sorted w.H.y_mode (w.H.y_sorted s hs) (family c.formed w d) hx mx h
    change Prov _ _ _ (interp b ((w.fr a).push x))
    rw [← opening]; exact z
  . intro w a d h
    obtain ⟨s,hs⟩:=w.Y.triple.domain.1
    apply w.L.all_intro_future w.Y w.H.y_sorted w.H.y_mode (w.H.y_sorted s hs) (family c.formed w d)
    intro Δ δ e x hx mx
    rw [bodyRen,opening]
    let t:=(w.fr a).ren e.idx
    have dx:(w.future e).tm .y x:=⟨tyRen .y w.B e.idx ▸ hx,mx⟩
    apply c.build (w.future e) (a:=(t.push x).slot) ⟨dx,slotsRen e d⟩
    intro Θ θ q
    change J _ _ _ ((t.push x).ren q.idx)
    rw [Frame.renPush]; dsimp only [t]; simp only [Frame.ren,SpecC.ren_comp,LogC.ren_comp,QuantC.ren_comp,Tm.ren_comp]
    apply h _ _ (e.comp q) _ _ (q.moded mx)
    change Ty _ _ _ (K.y.ty (w.B.rename (q.idx ∘ e.idx)))
    rw [← tyRen,← Tm.ren_comp]; exact q.typing hx
abbrev invariantClause:=show Clause [.v] (support .invariant:F S _) _ from
  cY (cY (carr (sae v1 v0) (catom (siff (sev v2 v1) (sev v2 v0)))))
end SF
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
open SF
lemma singletonInvariant {a:Tm S} (ha:Ty P Γ a B.yType) (ma:Moded γ a .data):
    Prov P Γ γ (B.at_propertyG L.code KY.code KP.code (B.graftQ_singletonPred L.code KY.code KP.code a)):=by
  apply (one invariantClause ((World.mk H KY KP)) (H.graftQ_singletonTyped KY KP ha ma)).2
  intro Δ δ e b hb mb c hc mc eq
  let F:=H.rename e
  let Y:=KY.rename e
  let Z:=KP.rename e
  have aa:=y_typed_ren (B:=B) e ha
  have ab:=F.graftQ_singletonRead Y Z aa (e.moded ma) hb mb
  have ac:=F.graftQ_singletonRead Y Z aa (e.moded ma) hc mc
  have s:=F.graftQ_aePivot Y Z hb mb aa (e.moded ma) hb mb (F.obs.at_ae_refl Y Z hb mb)
  have t:=F.graftQ_aePivot Y Z hb mb aa (e.moded ma) hc mc eq
  have h:=F.graftQ_singletonTyped Y Z aa (e.moded ma)
  have x:=F.ev_formula h.1 h.2 hb mb
  have y:=F.ev_formula h.1 h.2 hc mc
  let pred:=(B.graftQ_singletonPred L.code KY.code KP.code a).rename e.idx
  change Prov _ _ _ ((L.rename e).iff ((B.rename e.idx).ev pred b) ((B.rename e.idx).ev pred c))
  simp only [pred,graftQ_singletonPred,SF.evalRen,List.map_cons,List.map_nil]
  exact (L.rename e).iff_of_equivalent x y (EquivF.trans ab (EquivF.trans s.symm (EquivF.trans t ac.symm)))
end Form
end SpecC
end
section
namespace SpecC
universe u
variable {S:Type u} [Qsem:ProbeSem S] {P:Specification S}
variable (B:SpecC S)
namespace Graft
open PairC
variable (l:LogC S) (y z:QuantC S)
lemma param_ren (ρ:Nat -> Nat):(param B l y z).rename ρ = param (B.rename ρ) (l.rename ρ) (y.rename ρ) (z.rename ρ):=by
  unfold param
  rw [PairC.tree_ren]
  simp only [PairC.packetType,PairC.car,DWrap.apply_ren,ProbeC.rawType_ren]
  congr 1
  funext i
  unfold arm
  split <;> simp only [ite_true,ite_false,PairC.recBody_ren,at_diagBody,Tm.compose_ren,at_propertyBody,SF.boundRen,List.map_cons,List.map_nil,DWrap.reencodeBody_ren,DWrap.apply_ren,ProbeC.rawType_ren,Form.Reader.leaf_ren,LogC.ren_bottom,Tm.ren_comp] <;> first | rfl | (split <;> simp only [Form.Reader.leaf_ren,LogC.ren_bottom,Tm.ren_comp] <;> rfl)
end Graft
lemma graftEnvRename (L:LogC S) (KY KP:QuantC S) (y z:Tm S) (ρ:Nat -> Nat):
    (B.rel.envEq L KP B.type (Graft.param B L KY KP) y z).rename ρ = (B.rename ρ).rel.envEq (L.rename ρ) (KP.rename ρ) (B.rename ρ).type (Graft.param (B.rename ρ) (L.rename ρ) (KY.rename ρ) (KP.rename ρ)) (y.rename ρ) (z.rename ρ):=by
  simp only [RelC.envEq,ChanC.relation_ren,RelC.baseTy_ren,RelC.rotatedQuery_ren,Graft.param_ren,
    SpecC.rename,rel,ObsC.rename,RelC.rename,RelC.chan,ChanC.rename,ProbeC.rename]
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma graftFamily:L.Family B.predType (B.rel.rotatedQuery L.code 0 B.type (Graft.param B L.code KY.code KP.code)):=H.relFormed.rotatedFamily H.type_sorted H.type_mode (Graft.run H KY KP).1.1 (Graft.run H KY KP).1.2 KP.triple.domain.1 0
lemma graftClassifier (a b:(GraftQ.Point P Γ γ B.yType)):Prov P Γ γ ((B.rel.envEq L.code KP.code B.type (Graft.param B L.code KY.code KP.code)) a b) ↔ Prov P Γ γ ((B.obs.at_ae L.code KY.code KP.code) a b):=by
  let R:=H.relFormed.chan
  have G:=H.graftFamily KY KP
  constructor
  . intro eq
    have ht:=H.graftQ_singletonTyped KY KP a.2.1 a.2.2
    have good:=(Graft.readG H KY KP ⟨_,ht⟩).2.prove (H.singletonInvariant KY KP a.2.1 a.2.2)
    have test:=R.relation_elim KP H.base_sorted H.base_mode G (H.shape ▸ a.2.1) a.2.2 (H.shape ▸ b.2.1) b.2.2 ht.1 ht.2 eq good
    have hit:=(H.graftQ_singletonRead KY KP a.2.1 a.2.2 a.2.1 a.2.2).2.prove (H.obs.at_ae_refl KY KP a.2.1 a.2.2)
    exact (H.graftQ_singletonRead KY KP a.2.1 a.2.2 b.2.1 b.2.2).1.prove (test.1.prove hit)
  . intro eq
    apply R.relation_intro KP H.base_sorted H.base_mode G (H.shape ▸ a.2.1) a.2.2 (H.shape ▸ b.2.1) b.2.2
    intro Δ δ e v hv mv hg
    change Prov _ _ _ (((B.rel.rotatedQuery L.code 0 B.type (Graft.param B L.code KY.code KP.code)).rename (Tm.liftRen e.idx)).instantiate v) at hg
    rw [RelC.rotatedQuery_ren,Graft.param_ren] at hg
    have vt:Ty P Δ v (B.rename e.idx).predType:=by simpa only [predType,baseTy_ren,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hv
    let W:=SF.World.mk (H.rename e) (KY.rename e) (KP.rename e)
    have good:=(Graft.readG W.H W.Y W.Z ⟨v,vt,mv⟩).1.prove hg
    have eq':=eq.rename e
    rw [ObsC.at_ae_ren] at eq'
    have A:=y_typed_ren (B:=B) e a.2.1
    have B':=y_typed_ren (B:=B) e b.2.1
    have iff':=SF.useOne SF.invariantClause W ⟨vt,mv⟩ good _ A (e.moded a.2.2) _ B' (e.moded b.2.2) eq'
    have hh:=W.L.equivalent_of_iff (W.H.ev_formula vt mv A (e.moded a.2.2)) (W.H.ev_formula vt mv B' (e.moded b.2.2)) iff'
    change EquivF _ _ _ ((B.rename e.idx).ev v _) ((B.rename e.idx).ev v _) at hh
    simpa only [ev,baseTy_ren,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hh
lemma graftEnvEquivalent (a b:(GraftQ.Point P Γ γ B.yType)):EquivF P Γ γ ((B.rel.envEq L.code KP.code B.type (Graft.param B L.code KY.code KP.code)) a b) ((B.obs.at_ae L.code KY.code KP.code) a b):=by
  have fr:L.Fml ((B.rel.envEq L.code KP.code B.type (Graft.param B L.code KY.code KP.code)) a b):=H.relFormed.chan.relation_formula KP H.base_sorted H.base_mode (H.graftFamily KY KP) (H.shape ▸ a.2.1) a.2.2 (H.shape ▸ b.2.1) b.2.2
  apply fr.equivalent_of_future (H.obs.at_ae_formula KY KP a.2.1 a.2.2 b.2.1 b.2.2)
  all_goals
    intro Δ δ e he
    simp only [graftEnvRename,ObsC.at_ae_ren] at he ⊢
    have h:=(H.rename e).graftClassifier (KY.rename e) (KP.rename e) ⟨_,y_typed_ren (B:=B) e a.2.1,e.moded a.2.2⟩ ⟨_,y_typed_ren (B:=B) e b.2.1,e.moded b.2.2⟩
    first | exact h.mp he | exact h.mpr he
lemma graftEnvRead {a y:Tm S}
    (ha:Ty P Γ a B.yType) (ma:Moded γ a .data)
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    EquivF P Γ γ (B.ev ((B.rel.envAnchor L.code KP.code B.type (Graft.param B L.code KY.code KP.code)) a) y) (B.obs.at_ae L.code KY.code KP.code a y):=by
  let c:=H.relFormed.chan
  have G:=H.graftFamily KY KP
  obtain ⟨s,hs⟩:=H.relFormed.probe.funTriple.domain.1
  have fam:=c.classBody_family KP H.base_sorted H.base_mode G (H.shape ▸ ha) ma
  have beta:=c.pred_evaluation H.base_sorted H.base_mode fam (H.relFormed.probe.raw_sorted H.type_sorted s hs) (H.shape ▸ hy) my
  rw [ChanC.classBody_instantiate] at beta
  have hr:=H.round_typed hy my
  have ht:=H.relFormed.envTyped KP H.type_sorted H.type_mode (Graft.run H KY KP).1.1 (Graft.run H KY KP).1.2 (H.shape ▸ ha) ma
  have ff:=H.ev_formula ht.1 ht.2 hy my
  exact H.graftQ_readRounded KY KP ff ha ma hy my (EquivF.trans beta (H.graftEnvEquivalent KY KP ⟨_,hr⟩ ⟨a,ha,ma⟩))
end Form
end SpecC
end
section
namespace SpecC.Graft
open PairC
variable {S:Type u} [Q:ProbeSem S] {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S} (H:B.Form L I J k p n g j h) (Y:L.Route j) (Z:L.Route h)
include H
lemma tagRead (q:Datum P Γ γ B.predType) (a:Datum P Γ γ B.yType):
    let m:=param B L.code Y.code Z.code
    let r:=B.rel.envAnchor L.code Z.code B.type m a
    let v:=Form.Reader.pred B L.code ((B.rel.probe.doubled).packet B.rel.chan.predicate L.code (B.rel.probe.rawType B.type) q r)
    ∀ (b:Bool) (x:Datum P Γ γ B.xType),EquivF P Γ γ (B.ev v (B.obs.tagged L.code (if b then 1 else 2) x))
      (if b then B.ev q (B.obs.tagged L.code 0 x) else B.obs.at_ae L.code Y.code Z.code a (B.obs.tagged L.code 0 x)):=by
  have typ:=(run H Y Z).1
  let r:Datum P Γ γ B.predType:=⟨_,H.relFormed.envTyped Z H.type_sorted H.type_mode typ.1 typ.2 (H.shape ▸ a.2.1) a.2.2⟩
  exact fun b x => Form.Reader.packetRead H Y Z b q.2.1 q.2.2 r.2.1 r.2.2 a.2.1 a.2.2 (fun _ => H.graftEnvRead Y Z a.2.1 a.2.2) x.2.1 x.2.2
end SpecC.Graft
end
section
namespace SpecC.Graft
local instance {S:Type u}:ProbeSem S:=packetSem
variable {S:Type u}
open PairC
variable {P:Specification S} {Γ:Ctx S} {γ:Modes} {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S} (H:B.Form L I J k p n g j h) (Y:L.Route j) (Z:L.Route h)
include H
lemma partTwice (i:Datum P Γ γ B.xPredType) (y:Datum P Γ γ B.yType):
    EquivF P Γ γ (B.ev ((B.rel.part L.code B.type (param B L.code Y.code Z.code)) ((ProbeSem.act (B.rel) L.code Y.code Z.code) i)) y) ((B.rel.chan.eval B.rel.probe.car) i ((B.rel.packetLift L.code Y.code Z.code B.type (param B L.code Y.code Z.code)) (B.round (B.round y)))):=by
  have m:=(run H Y Z).1
  let hr:=H.relFormed
  have p:=hr.packetReadProbe_typed Y Z i.2.1 i.2.2
  have r:=H.round_typed y.2.1 y.2.2
  exact EquivF.trans
    (hr.part_evaluation H.type_sorted H.type_mode m.1 m.2 p.1 p.2 (H.shape ▸ y.2.1) y.2.2)
    (packetProbeCut H Y Z i ⟨_,r⟩)
lemma packetSlots (i:Datum P Γ γ B.xPredType) (x y:Datum P Γ γ B.xType) (left:Bool):
    EquivF P Γ γ (B.ev ((fun v a => Form.Reader.pred B L.code (B.rel.probe.doubled.packet B.rel.chan.predicate L.code (B.rel.probe.rawType B.type) ((B.rel.part L.code B.type (param B L.code Y.code Z.code)) v) ((B.rel.envAnchor L.code Z.code B.type (param B L.code Y.code Z.code)) a))) ((ProbeSem.act (B.rel) L.code Y.code Z.code) i) ((B.obs.tagged L.code 0) x)) (B.obs.tagged L.code (if left then 1 else 2) y))
      (if left then (B.rel.chan.eval B.rel.probe.car) i ((B.rel.packetLift L.code Y.code Z.code B.type (param B L.code Y.code Z.code)) (B.round (B.round ((B.obs.tagged L.code 0) y)))) else (B.rel).at_xCompare L.code Y.code Z.code x y):=by
  let hr:=H.relFormed
  have m:=(run H Y Z).1
  have p:=hr.packetReadProbe_typed Y Z i.2.1 i.2.2
  have q:=hr.part_typed H.type_sorted H.type_mode m.1 m.2 p.1 p.2
  have a:=H.tagged_typed 0 x.2.1 x.2.2
  have t:=H.tagged_typed 0 y.2.1 y.2.2
  have e:=tagRead H Y Z ⟨_,q⟩ ⟨_,a⟩ left y
  cases left
  . have k:=H.tagged_typed 2 y.2.1 y.2.2
    exact EquivF.trans e (H.obs.at_ae_tagged_same Y Z 0 x.2.1 x.2.2 y.2.1 y.2.2)
  . have k:=H.tagged_typed 1 y.2.1 y.2.2
    exact EquivF.trans e (partTwice H Y Z i ⟨_,t⟩)
end SpecC.Graft
end
section
namespace SpecC
universe u
variable {S:Type u} {P:Specification S}
variable (B:SpecC S)
namespace Graft
variable [ProbeSem S]
open PairC
variable (l:LogC S) (y z:QuantC S)
lemma param_sub (σ:SubEnv S):(param B l y z).subst σ = param (B.subst σ) (l.subst σ) (y.subst σ) (z.subst σ):=by
  unfold param
  rw [PairC.tree_sub]
  simp only [PairC.packetType,PairC.car,DWrap.apply_sub,ProbeC.rawType_sub]
  congr 1
  funext i
  unfold arm
  split <;> simp only [ite_true,ite_false,PairC.recBody_sub,at_diagBody,Tm.compose_sub,at_propertyBody,SF.boundSub,List.map_cons,List.map_nil,DWrap.reencodeBody_sub,DWrap.apply_sub,ProbeC.rawType_sub,Form.Reader.leafBody,at_propertyR,SF.evalSub,Form.Reader.pred_sub,SpecC.sub_ren,SpecC.ren_sub,LogC.sub_ren,LogC.ren_sub,QuantC.subst,QuantC.rename,PWrap.sub_ren,PWrap.ren_sub,Tm.subst,Tm.liftSub,LogC.sub_bottom,Tm.sub_ren,Tm.ren_sub] <;> first | rfl | (split <;> simp only [Form.Reader.leafBody,at_propertyR,SF.evalSub,List.map_cons,List.map_nil,Form.Reader.pred_sub,SpecC.sub_ren,SpecC.ren_sub,LogC.sub_ren,LogC.ren_sub,QuantC.subst,QuantC.rename,PWrap.sub_ren,PWrap.ren_sub,Tm.subst,Tm.liftSub,LogC.sub_bottom,Tm.sub_ren,Tm.ren_sub] <;> rfl)
end Graft
local instance:ProbeSem S:=packetSem
namespace SF
def packetPart:Unary S:=⟨fun b l y k a => b.rel.part l b.type (Graft.param b l y k) a,fun b l y k a σ => by
  simp only [RelC.part_sub,Graft.param_sub]; rfl⟩
def packetLift:Unary S:=⟨fun b l y k a => b.rel.packetLift l y k b.type (Graft.param b l y k) a,fun b l y k a σ => by
  simp only [RelC.packetLift_sub,Graft.param_sub]; rfl⟩
def packetReader:Binary S:=⟨fun b l y k q a => Form.Reader.pred b l (b.rel.probe.doubled.packet b.rel.chan.predicate l (b.rel.probe.rawType b.type) q (b.rel.envAnchor l k b.type (Graft.param b l y k) a)),fun b l y k q a σ => by
  simp only [Form.Reader.pred_sub,PairC.packet,PairC.reader,PairC.tree_sub,DWrap.evalCallback_sub,apply_ite (Tm.subst σ),ProbeC.rawType_sub,RelC.envAnchor,ChanC.classPred_sub,RelC.baseTy_sub,RelC.rotatedQuery_sub,Graft.param_sub]; rfl⟩
def delta (a:F S n):F S n:=.op packetLift (.tag 0 a)
end SF
def pk_part (L:LogC S) (KY KP:QuantC S) (v:Tm S):=SF.eval B L KY KP [v] (.op SF.packetPart (.var (0:Fin 1)))
def pk_lift (L:LogC S) (KY KP:QuantC S) (v:Tm S):=SF.eval B L KY KP [v] (.op SF.packetLift (.var (0:Fin 1)))
def pk_delta (L:LogC S) (KY KP:QuantC S) (v:Tm S):=SF.eval B L KY KP [v] (SF.delta (.var (0:Fin 1)))
def pk_reader (L:LogC S) (KY KP:QuantC S) (q a:Tm S):=SF.eval B L KY KP [q,a] (.pairOp SF.packetReader (.var (0:Fin 2)) (.var 1))
lemma delta_asLift (L:LogC S) (KY KP:QuantC S) (x:Tm S):B.pk_delta L KY KP x = B.pk_lift L KY KP (B.obs.tagged L 0 x):=by rfl
abbrev pk_delta_ren (L:LogC S) (KY KP:QuantC S) (x:Tm S) (ρ:Nat -> Nat):=SF.evalRen B L KY KP [x] (SF.delta (.var (0:Fin 1))) ρ
namespace Form
open PairC
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma pk_part_typed {v:Tm S}
    (hv:Ty P Γ v B.rel.probe.car) (mv:Moded γ v .data):
    Ty P Γ (B.pk_part L.code KY.code KP.code v) B.predType /\ Moded γ (B.pk_part L.code KY.code KP.code v) .data:=
  H.relFormed.part_typed H.type_sorted H.type_mode (Graft.run H KY KP).1.1 (Graft.run H KY KP).1.2 hv mv
lemma pk_lift_typed {y:Tm S}
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    Ty P Γ (B.pk_lift L.code KY.code KP.code y) B.xType /\ Moded γ (B.pk_lift L.code KY.code KP.code y) .data:=
  H.relFormed.packetLift_typed KY KP H.type_sorted H.type_mode (Graft.run H KY KP).1.1 (Graft.run H KY KP).1.2 (H.shape ▸ hy) my
lemma pk_delta_typed {x:Tm S} (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    Ty P Γ (B.pk_delta L.code KY.code KP.code x) B.xType /\ Moded γ (B.pk_delta L.code KY.code KP.code x) .data:=by
  have ht:=H.tagged_typed 0 hx mx
  rw [delta_asLift]
  exact H.pk_lift_typed KY KP ht.1 ht.2
lemma pk_reader_typed (q:Datum P Γ γ B.predType) (a:Datum P Γ γ B.yType):
    Ty P Γ ((B.pk_reader L.code KY.code KP.code) q a) B.predType /\ Moded γ ((B.pk_reader L.code KY.code KP.code) q a) .data:=by
  have m:=(Graft.run H KY KP).1
  have hr:=H.relFormed
  have r:=hr.envTyped KP H.type_sorted H.type_mode m.1 m.2 (H.shape ▸ a.2.1) a.2.2
  have w:=(hr.probe.pairFormed.packetSpec hr.chan.predicate (hr.probe.raw_sorted H.type_sorted) (hr.probe.raw_mode H.type_mode) q ⟨_,r⟩).1
  exact Reader.predTyped H w.1 w.2
abbrev partImage (i:Datum P Γ γ B.xPredType):Datum P Γ γ B.predType:=
  let u:=H.relFormed.packetReadProbe_typed KY KP i.2.1 i.2.2
  ⟨_,H.pk_part_typed KY KP u.1 u.2⟩
lemma pk_part_probe_eval_compare {i c y:Tm S}
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (hc:Ty P Γ c B.xPredType) (mc:Moded γ c .data)
    (hy:Ty P Γ y B.yType) (my:Moded γ y .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car i c)):
    EquivF P Γ γ (B.ev (B.pk_part L.code KY.code KP.code (B.rel.packetReadProbe L.code KY.code KP.code i)) y)
      (B.ev (B.pk_part L.code KY.code KP.code (B.rel.packetReadProbe L.code KY.code KP.code c)) y):=by
  let R:=H.relFormed
  have r:=H.round_typed hy my
  have rr:=H.round_typed r.1 r.2
  have hl:=H.pk_lift_typed KY KP rr.1 rr.2
  exact (Graft.partTwice H KY KP ⟨i,hi,mi⟩ ⟨y,hy,my⟩).trans
    ((R.chan.predCmp_elim R.probe.carSort R.probe.carMode KY hi mi hc mc hl.1 hl.2 he).trans
      (Graft.partTwice H KY KP ⟨c,hc,mc⟩ ⟨y,hy,my⟩).symm)
omit H in
lemma pk_xPred_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {v:Tm S}
    (hv:Ty P Γ v B.xPredType):Ty P Δ (v.rename e.idx) (B.rename e.idx).xPredType:=by
  simpa only [xPredType_ren] using e.typing hv
structure PullbackImage (i:Datum P Γ γ B.xPredType) (a:Datum P Γ γ B.yType):Prop where
  typed:Ty P Γ ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) i) a) B.predType /\ Moded γ ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) i) a) .data
  source:L.Fml (B.rel.at_le L.code KY.code KP.code i (B.pk_lift L.code KY.code KP.code a))
  image:L.Fml (B.at_propertyR L.code KY.code KP.code ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) i) a))
  cut:EquivF P Γ γ (B.rel.at_le L.code KY.code KP.code i (B.pk_lift L.code KY.code KP.code a)) (B.at_propertyR L.code KY.code KP.code ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) i) a))
  read (left:Bool) (x:Datum P Γ γ B.xType):EquivF P Γ γ
    (B.ev ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) i) a) (B.obs.tagged L.code (if left then 1 else 2) x))
    (if left then B.ev ((partImage H KY KP) i) (B.obs.tagged L.code 0 x) else (B.obs.at_ae L.code KY.code KP.code) a (B.obs.tagged L.code 0 x))
lemma pullbackImage (i a):PullbackImage H KY KP i a:=by
  let R:=H.relFormed
  have p:=H.pk_reader_typed KY KP ((partImage H KY KP) i) a
  have w:=H.pk_lift_typed KY KP a.2.1 a.2.2
  exact ⟨p,R.at_le_formula KY KP i.2.1 i.2.2 w.1 w.2,H.at_propertyR_formula KY KP p.1 p.2,
    Graft.packetCut H KY KP ⟨_,R.packetReadProbe_typed KY KP i.2.1 i.2.2⟩ a,Graft.tagRead H KY KP ((partImage H KY KP) i) a⟩
lemma roundedHere (i c:Datum P Γ γ B.xPredType) (a b:Datum P Γ γ B.yType)
    (ep:Prov P Γ γ ((B.rel.chan.predCmp L.code KY.code B.rel.probe.car) i c)) (ea:Prov P Γ γ ((B.obs.at_ae L.code KY.code KP.code) a b)):
    Tagged.Here B L.code P Γ γ ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) i) a) ((B.pk_reader L.code KY.code KP.code) ((partImage H KY KP) c) b):=by
  intro t ht x hx mx
  have z:=H.tagged_typed 0 hx mx
  have A:=pullbackImage H KY KP i a
  have D:=pullbackImage H KY KP c b
  have cases':t = 1 ∨ t = 2:=by omega
  rcases cases' with rfl | rfl
  . exact (A.read true ⟨_,hx,mx⟩).trans ((H.pk_part_probe_eval_compare KY KP i.2.1 i.2.2 c.2.1 c.2.2 z.1 z.2 ep).trans (D.read true ⟨_,hx,mx⟩).symm)
  . have pivot:=H.graftQ_aePivot KY KP a.2.1 a.2.2 z.1 z.2 b.2.1 b.2.2 ea
    have refl:=H.graftQ_aePivot KY KP b.2.1 b.2.2 z.1 z.2 b.2.1 b.2.2 (H.obs.at_ae_refl KY KP b.2.1 b.2.2)
    exact (A.read false ⟨_,hx,mx⟩).trans (pivot.trans (refl.symm.trans (D.read false ⟨_,hx,mx⟩).symm))
abbrev yFuture {Δ δ} (e:Emb P Γ γ Δ δ) (a:Datum P Γ γ B.yType):Datum P Δ δ (B.rename e.idx).yType:=
  ⟨_,y_typed_ren (B:=B) e a.2.1,e.moded a.2.2⟩
lemma roundedImage (i c:Datum P Γ γ B.xPredType) (a b:Datum P Γ γ B.yType)
    (ep:Prov P Γ γ ((B.rel.chan.predCmp L.code KY.code B.rel.probe.car) i c)) (ea:Prov P Γ γ ((B.obs.at_ae L.code KY.code KP.code) a b)):
    EquivF P Γ γ (B.rel.at_le L.code KY.code KP.code i (B.pk_lift L.code KY.code KP.code a)) (B.rel.at_le L.code KY.code KP.code c (B.pk_lift L.code KY.code KP.code b)):=by
  have A:=pullbackImage H KY KP i a
  have D:=pullbackImage H KY KP c b
  refine A.cut.trans (EquivF.trans ?_ D.cut.symm)
  apply Tagged.at_propertyR_respect H KY KP A.typed.1 A.typed.2 D.typed.1 D.typed.2
  refine ⟨roundedHere H KY KP i c a b ep ea,?_⟩
  intro Δ δ e
  simp only [partImage,pk_reader,pk_part,SF.evalRen,List.map_cons,List.map_nil,RelC.packetReadProbe_ren,rel_ren]
  have ea':=ea.rename e
  rw [ObsC.at_ae_ren] at ea'
  exact roundedHere (H.rename e) (KY.rename e) (KP.rename e)
    ⟨_,pk_xPred_typed_ren (B:=B) e i.2.1,e.moded i.2.2⟩ ⟨_,pk_xPred_typed_ren (B:=B) e c.2.1,e.moded c.2.2⟩
    (yFuture e a) (yFuture e b)
    (RelC.Form.predComparison_ren (R:=B.rel) KY e ep) ea'
lemma futureImage {Δ δ} (e:Emb P Γ γ Δ δ) (a b:Datum P Γ γ B.yType)
    (ea:Prov P Γ γ ((B.obs.at_ae L.code KY.code KP.code) a b)) (i c:Datum P Δ δ (B.rename e.idx).xPredType)
    (ep:Prov P Δ δ ((B.rename e.idx).rel.chan.predCmp (L.code.rename e.idx) (KY.code.rename e.idx) (B.rename e.idx).rel.probe.car i c)):
    let F:=B.rename e.idx
    let le:=F.rel.at_le (L.rename e).code (KY.rename e).code (KP.rename e).code
    let lift:=F.pk_lift (L.rename e).code (KY.rename e).code (KP.rename e).code
    EquivF P Δ δ (le i (lift (yFuture e a))) (le c (lift (yFuture e b))):=by
  have eqv:=ea.rename e
  rw [ObsC.at_ae_ren] at eqv
  exact roundedImage (H.rename e) (KY.rename e) (KP.rename e) i c (yFuture e a) (yFuture e b) ep eqv
lemma pk_lift_congr {a b:Tm S}
    (ha:Ty P Γ a B.yType) (ma:Moded γ a .data)
    (hb:Ty P Γ b B.yType) (mb:Moded γ b .data)
    (he:Prov P Γ γ (B.obs.at_ae L.code KY.code KP.code a b)):
    Prov P Γ γ (B.rel.at_xCompare L.code KY.code KP.code (B.pk_lift L.code KY.code KP.code a) (B.pk_lift L.code KY.code KP.code b)):=by
  have la:=H.pk_lift_typed KY KP ha ma
  have lb:=H.pk_lift_typed KY KP hb mb
  apply H.relFormed.at_xCompare_intro KY KP la.1 la.2 lb.1 lb.2
  intro Δ δ e i hi mi
  simp only [pk_lift,SF.evalRen,List.map_cons,List.map_nil]
  let R:=(H.rename e).relFormed
  apply futureImage H KY KP e ⟨_,ha,ma⟩ ⟨_,hb,mb⟩ he ⟨_,hi,mi⟩ ⟨_,hi,mi⟩
  apply R.chan.predCmp_intro R.probe.carSort R.probe.carMode (KY.rename e) hi mi hi mi
  intro Θ θ f x hx mx
  let R':=((H.rename e).rename f).relFormed
  simp only [ProbeC.car_ren] at hx ⊢
  exact (R'.chan.eval_formula R'.probe.carSort R'.probe.carMode (pk_xPred_typed_ren (B:=B.rename e.idx) f hi) (f.moded mi) hx mx).equivalent_refl
lemma pk_delta_congr {x y:Tm S}
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hy:Ty P Γ y B.xType) (my:Moded γ y .data)
    (he:Prov P Γ γ (B.rel.at_xCompare L.code KY.code KP.code x y)):
    Prov P Γ γ (B.rel.at_xCompare L.code KY.code KP.code (B.pk_delta L.code KY.code KP.code x) (B.pk_delta L.code KY.code KP.code y)):=by
  have tx:=H.tagged_typed 0 hx mx
  have ty:=H.tagged_typed 0 hy my
  simp only [delta_asLift]
  exact H.pk_lift_congr KY KP tx.1 tx.2 ty.1 ty.2 ((H.obs.at_ae_tagged_same KY KP 0 hx mx hy my).2.prove he)
lemma pk_lift_valid {a:Tm S}
    (ha:Ty P Γ a B.yType) (ma:Moded γ a .data):
    Prov P Γ γ (B.rel.at_valid L.code KY.code KP.code (B.pk_lift L.code KY.code KP.code a)):=by
  have la:=H.pk_lift_typed KY KP ha ma
  apply H.relFormed.write₂ KY KP true la
  intro Δ δ e i c hi hc _ he
  change EquivF _ _ _ ((B.rename e.idx).rel.at_le _ _ _ i ((B.pk_lift L.code KY.code KP.code a).rename e.idx)) ((B.rename e.idx).rel.at_le _ _ _ c ((B.pk_lift L.code KY.code KP.code a).rename e.idx))
  simp only [pk_lift,SF.evalRen,List.map_cons,List.map_nil]
  exact futureImage H KY KP e ⟨_,ha,ma⟩ ⟨_,ha,ma⟩ (H.obs.at_ae_refl KY KP ha ma) ⟨_,hi⟩ ⟨_,hc⟩ he
lemma pk_delta_valid {x:Tm S} (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    Prov P Γ γ (B.rel.at_valid L.code KY.code KP.code (B.pk_delta L.code KY.code KP.code x)):=by
  have t:=H.tagged_typed 0 hx mx
  rw [delta_asLift]
  exact H.pk_lift_valid KY KP t.1 t.2
end Form
end SpecC
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace SpecC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
lemma xPred_typed_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {v:Tm S}
    (hv:Ty P Γ v B.xPredType):Ty P Δ (v.rename e.idx) (B.rename e.idx).xPredType:=by
  simpa only [xPredType_ren] using e.typing hv
end SpecC.Form
end
section
universe u
variable {S:Type u} {P:Specification S}
namespace SpecC.Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (KY:L.Route j)
lemma xComparison_ren {Δ:Ctx S} {δ:Modes} (e:Emb P Γ γ Δ δ) {v c:Tm S}
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car v c)):
    Prov P Δ δ ((B.rename e.idx).rel.chan.predCmp (L.rename e).code (KY.rename e).code
      (B.rename e.idx).rel.probe.car (v.rename e.idx) (c.rename e.idx)):=by
  simpa only [ChanC.predCmp_ren,ProbeC.car_ren,rel_ren,Setup.code_ren,QRoute.code_ren,rel,SpecC.rename,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using he.rename e
end SpecC.Form
section
namespace SpecC
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C}
lemma exists_formed (hC:IsComponent (PrimaryEdge P) C)
    (ho:∃ r ∈ C,SignedPath (PrimaryEdge P) r r true) (hf:ForbiddenConfiguration P C):
    ∃ (B:SpecC S) (I J k p n g j h:Set S),
      B.Form L I J k p n g j h /\ DirectLayer P C j /\ DirectLayer P C h:=by
  obtain ⟨r,hr,ho⟩:=ho
  obtain ⟨D,hD,I,J,k,s,p,n,g,j,h,ht,hJ,hk,hs,hax,hζ,htr,hp,hg,hn,hα,hβ,hκ,hj,hLam,hh,_,hη⟩:=hf.chan_paths
  obtain ⟨b,hδ⟩:=hD.connected hs hk
  have path {I J b} (h:SignedPath (SecondaryEdge P C) I J b):∃ R:DWrap S b,R.Form L I J:=by
    cases b <;> exact (DWrap.Form.identity (L:=L) (I:=I)).path hC hr ho h
  obtain ⟨Rδ,hRδ⟩:=path hδ
  obtain ⟨Rret,hRret⟩:=path (hD.matched_return hs hk hδ)
  obtain ⟨Rα,hRα⟩:=path hα
  obtain ⟨Rβ,hRβ⟩:=path hβ
  obtain ⟨Rκ,hRκ⟩:=path hκ
  obtain ⟨RLam,hRLam⟩:=path hLam
  obtain ⟨Rη,hRη⟩:=path hη
  obtain ⟨Rζ,hRζ⟩:=(PosWrap.Form.identity (W:=L.wits) (I:=AxProfile P s)).path hζ
  obtain ⟨U,hU⟩:=DataTail.Form.exists_tail (L:=L) hC hr ho hn
  let Q:ProbeC S:=⟨s,b,Rδ,Rα,Rβ,Rκ,Rζ,U⟩
  have hQ:Q.Form L I J k p n g:=⟨ht,htr,hax,hRδ,hRα,hRβ,hRκ,hRζ,hU⟩
  let F:DWrap S true:=Rβ.append (DWrap.reindex (c:=false) (by cases b <;> rfl) (Rret.append Rδ))
  have e (X:Tm S):F.apply X = Rδ.apply (Rret.apply (Rβ.apply X)):=by
    simp only [F,DWrap.apply_append,DWrap.apply_reindex]
  refine ⟨⟨⟨⟨Q,RLam,Rη⟩,⟨Rβ,Rα⟩,⟨F,RLam⟩⟩,Rret.apply (Rβ.apply (Rα.apply (Rβ.apply (Rα.apply Q.car))))⟩,
    I,J,k,p,n,g,j,h,⟨⟨⟨hQ,⟨hRLam,hRα,hRη⟩⟩,⟨hRβ,hRα⟩,hRβ.append ((hRret.append hRδ).reindex (c:=false) _),hRLam⟩,
    hRret.sorted (hRβ.sorted (hRα.sorted (hRβ.sorted (hRα.sorted hQ.carSort)))) s rfl,
    hRret.mode (hRβ.mode (hRα.mode (hRβ.mode (hRα.mode hQ.carMode)))),congrArg RLam.apply (e _),rfl,e _⟩,hj,hh⟩
end SpecC
end
end
section
namespace SpecC
universe u
variable {S:Type u} {P:Specification S}
local instance:ProbeSem S:=packetSem
variable (B:SpecC S)
namespace SF
def inverseBody (f:F S 2):F S 2:=.test (.var 1) f
def shift:F S 2:=inverseBody (SF.delta (.var 0))
end SF
def pk_shiftPredStep (L:LogC S) (KY KP:QuantC S) (v x:Tm S):=SF.eval B L KY KP [x,v] SF.shift
def pk_shiftPred (L:LogC S) (KY KP:QuantC S) (v:Tm S):=SF.eval B L KY KP [v] (.pred SF.shift)
abbrev pk_shiftPred_ren (L:LogC S) (KY KP:QuantC S) (v:Tm S) (ρ:Nat -> Nat):=SF.evalRen B L KY KP [v] (.pred SF.shift) ρ
abbrev pk_shiftPred_sub (L:LogC S) (KY KP:QuantC S) (v:Tm S) (σ:SubEnv S):=SF.evalSub B L KY KP [v] (.pred SF.shift) σ
namespace SF.Pullback
variable (f:F S 2) (w:World S)
abbrev Preserves:=∀ {v x y},w.tm .i v -> w.tm .x x -> w.tm .x y -> Prov w.P w.Γ w.γ ((w.B.rel.at_xCompare w.L.code w.Y.code w.Z.code) x y) ->
  Prov w.P w.Γ w.γ ((w.B.rel.at_xCompare w.L.code w.Y.code w.Z.code) ((fun v x => eval w.B w.L.code w.Y.code w.Z.code [x,v] f) v x) ((fun v x => eval w.B w.L.code w.Y.code w.Z.code [x,v] f) v y))
variable (typed:TermJdg [.x,.i] f .x)
include typed
lemma sorted:Fm [.x,.i] (inverseBody f):=stest v1 typed
variable {v x y:Tm S} (hv:w.tm .i v) (hx:w.tm .x x)
include hv hx
lemma rounded:EquivF w.P w.Γ w.γ ((w.B.rel.chan.eval w.B.rel.probe.car) ((fun v => eval w.B w.L.code w.Y.code w.Z.code [v] (F.pred (inverseBody f))) v) x) ((w.B.rel.chan.eval w.B.rel.probe.car) v ((fun v x => eval w.B w.L.code w.Y.code w.Z.code [x,v] f) v ((w.B.rel.chan.round w.B.rel.probe.car) x))):=readPred (sorted f typed) w (xs:=[v]) ⟨hv,trivial⟩ hx
omit hx in
lemma stable (pres:Preserves f w) (ext:Prov w.P w.Γ w.γ ((w.B.rel.at_extensional w.L.code w.Y.code w.Z.code) v)):Stable (ks:=[.i]) w [v] (inverseBody f):=by
  intro a b ha hb e
  have mapped {z} (hz:w.tm .x z):=typed w (a:=w.args [z,v]) ⟨hz,hv,trivial⟩
  exact w.H.relFormed.at_extensional_elim w.Y w.Z hv.1 hv.2 (mapped ha).1 (mapped ha).2
    (mapped hb).1 (mapped hb).2 ext (pres hv ha hb e)
lemma law (pres:Preserves f w) (ext:Prov w.P w.Γ w.γ ((w.B.rel.at_extensional w.L.code w.Y.code w.Z.code) v)):
    EquivF w.P w.Γ w.γ ((w.B.rel.chan.eval w.B.rel.probe.car) ((fun v => eval w.B w.L.code w.Y.code w.Z.code [v] (F.pred (inverseBody f))) v) x) ((w.B.rel.chan.eval w.B.rel.probe.car) v ((fun v x => eval w.B w.L.code w.Y.code w.Z.code [x,v] f) v x)) /\
    ∀ {y},w.tm .x y -> Prov w.P w.Γ w.γ ((w.B.rel.at_xCompare w.L.code w.Y.code w.Z.code) x y) ->
      EquivF w.P w.Γ w.γ ((w.B.rel.chan.eval w.B.rel.probe.car) ((fun v => eval w.B w.L.code w.Y.code w.Z.code [v] (F.pred (inverseBody f))) v) x) ((w.B.rel.chan.eval w.B.rel.probe.car) ((fun v => eval w.B w.L.code w.Y.code w.Z.code [v] (F.pred (inverseBody f))) v) y):=
  descend (sorted f typed) w (xs:=[v]) ⟨hv,trivial⟩ (stable f w typed hv pres ext) hx
omit hx in
lemma extensional (pres:∀ u,Preserves f u) (ext:Prov w.P w.Γ w.γ ((w.B.rel.at_extensional w.L.code w.Y.code w.Z.code) v)):
    Prov w.P w.Γ w.γ ((w.B.rel.at_extensional w.L.code w.Y.code w.Z.code) ((fun v => eval w.B w.L.code w.Y.code w.Z.code [v] (F.pred (inverseBody f))) v)):=by
  apply descendExt (sorted f typed) w (xs:=[v]) ⟨hv,trivial⟩
  intro Δ δ e
  have ex:=ext.rename e
  rw [RelC.at_extensional_ren] at ex
  intro x y hx hy he
  exact stable f (w.future e) typed ⟨Form.xPred_typed_ren (B:=w.B) e hv.1,e.moded hv.2⟩ (pres _) ex hx hy he
end SF.Pullback
namespace Form
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
open SF
omit H in
lemma deltaTyped:TermJdg [.x,.i] (SF.delta (.var 0):F S _) .x:=
  fun w _ d => w.H.pk_delta_typed w.Y w.Z d.1.1 d.1.2
omit H in
lemma deltaPreserves (w:World S):Pullback.Preserves (SF.delta (.var 0)) w:=
  fun {_ x y} _ hx hy => w.H.pk_delta_congr w.Y w.Z (x:=x) (y:=y) hx.1 hx.2 hy.1 hy.2
omit H in
lemma ssh:Fm [.x,.i] (shift:F S _):=Pullback.sorted (SF.delta (.var 0)) deltaTyped
abbrev pk_shiftPred_typed:=@T1 _ _ _ _ _ (spred ssh) ((World.mk H KY KP))
lemma pk_shiftPred_evaluation {v x:Tm S}
    (hv:Ty P Γ v B.xPredType) (mv:Moded γ v .data)
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    EquivF P Γ γ (B.rel.chan.eval B.rel.probe.car (B.pk_shiftPred L.code KY.code KP.code v) x)
      (B.pk_shiftPredStep L.code KY.code KP.code v (B.rel.chan.round B.rel.probe.car x)):=
  Pullback.rounded (SF.delta (.var 0)) ((World.mk H KY KP)) deltaTyped ⟨hv,mv⟩ ⟨hx,mx⟩
lemma pk_shiftPred_exact {v x:Tm S}
    (hv:Ty P Γ v B.xPredType) (mv:Moded γ v .data)
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hr:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code v)):
    EquivF P Γ γ (B.rel.chan.eval B.rel.probe.car (B.pk_shiftPred L.code KY.code KP.code v) x)
      (B.rel.chan.eval B.rel.probe.car v (B.pk_delta L.code KY.code KP.code x)):=
  (Pullback.law (SF.delta (.var 0)) ((World.mk H KY KP)) deltaTyped ⟨hv,mv⟩ ⟨hx,mx⟩ (deltaPreserves ((World.mk H KY KP))) hr).1
lemma pk_shiftPred_extensional {v:Tm S}
    (hv:Ty P Γ v B.xPredType) (mv:Moded γ v .data)
    (hr:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code v)):
    Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code (B.pk_shiftPred L.code KY.code KP.code v)):=
  Pullback.extensional (SF.delta (.var 0)) ((World.mk H KY KP)) deltaTyped ⟨hv,mv⟩ deltaPreserves hr
end Form
end SpecC
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
lemma pk_partLift {i:Tm S} (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (he:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code i)) {y:Tm S} (hy:Ty P Γ y B.yType) (my:Moded γ y .data):
    EquivF P Γ γ (B.ev (B.pk_part L.code KY.code KP.code ((B.rel.packetReadProbe L.code KY.code KP.code) i)) y) ((B.rel.chan.eval B.rel.probe.car) i (B.pk_lift L.code KY.code KP.code y)):=by
  have r:=H.round_typed hy my
  have c:=H.pk_lift_typed KY KP hy my
  have q {z:Tm S} (hz:Ty P Γ z B.xType) (mz:Moded γ z .data):= H.relFormed.chan.eval_formula H.relFormed.probe.carSort H.relFormed.probe.carMode hi mi hz mz
  have rr:=H.round_typed r.1 r.2
  have d:=H.pk_lift_typed KY KP rr.1 rr.2
  have rel:=H.obs.at_ae_trans KY KP rr.1 rr.2 r.1 r.2 hy my (H.graftQ_ae_round KY KP r.1 r.2) (H.graftQ_ae_round KY KP hy my)
  exact EquivF.trans
    (Graft.partTwice H KY KP ⟨i,hi,mi⟩ ⟨y,hy,my⟩)
    (H.relFormed.at_extensional_elim KY KP hi mi d.1 d.2 c.1 c.2 he (H.pk_lift_congr KY KP rr.1 rr.2 hy my rel))
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
lemma pk_readSlot {i:Tm S} (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (he:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code i)) {x:Tm S} (hx:Ty P Γ x B.xType) (mx:Moded γ x .data) {y:Tm S} (hy:Ty P Γ y B.xType) (my:Moded γ y .data) (right:Bool):
    EquivF P Γ γ (B.ev ((fun i x => B.pk_reader L.code KY.code KP.code (B.pk_part L.code KY.code KP.code ((B.rel.packetReadProbe L.code KY.code KP.code) i)) (B.obs.tagged L.code 0 x)) i x) (B.obs.tagged L.code (if right then 2 else 1) y))
      (if right then B.rel.at_xCompare L.code KY.code KP.code x y else (B.rel.chan.eval B.rel.probe.car) i (B.pk_delta L.code KY.code KP.code y)):=by
  have v:=H.relFormed.packetReadProbe_typed KY KP hi mi
  have p:=H.pk_part_typed KY KP v.1 v.2
  have tx:=H.tagged_typed 0 hx mx
  have y0:=H.tagged_typed 0 hy my
  cases right
  . have t:=H.tagged_typed 1 hy my
    exact EquivF.trans
      (Graft.tagRead H KY KP ⟨_,p⟩ ⟨_,tx⟩ true ⟨_,hy,my⟩) (H.pk_partLift KY KP hi mi he y0.1 y0.2)
  . exact Graft.packetSlots H KY KP ⟨_,hi,mi⟩ ⟨_,hx,mx⟩ ⟨_,hy,my⟩ false
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
lemma pk_slotAt {i:Tm S} (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (he:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code i)) {x:Tm S} (hx:Ty P Γ x B.xType) (mx:Moded γ x .data) {y:Tm S} (hy:Ty P Γ y B.xType) (my:Moded γ y .data):
    EquivF P Γ γ ((B.rel.chan.eval B.rel.probe.car) (B.rPred L.code KY.code KP.code ((fun i x => B.pk_reader L.code KY.code KP.code (B.pk_part L.code KY.code KP.code ((B.rel.packetReadProbe L.code KY.code KP.code) i)) (B.obs.tagged L.code 0 x)) i x)) y) ((B.rel.chan.eval B.rel.probe.car) (B.pk_shiftPred L.code KY.code KP.code i) y):=by
  have pr:=H.relFormed.packetReadProbe_typed KY KP hi mi
  have pp:=H.pk_part_typed KY KP pr.1 pr.2
  have tx:=H.tagged_typed 0 hx mx
  have px:=H.pk_reader_typed KY KP ⟨_,pp⟩ ⟨_,tx⟩
  have r:=H.relFormed.chan.round_typed H.relFormed.probe.carSort H.relFormed.probe.carMode hy my
  exact EquivF.trans (EquivF.trans (H.at_rPred_evaluation KY KP px.1 px.2 hy my) (H.pk_readSlot KY KP hi mi he hx mx r.1 r.2 false))
    (H.pk_shiftPred_evaluation KY KP hi mi hy my).symm
lemma pk_slot_pred_compare {v a:Tm S}
    (hv:Ty P Γ v B.xPredType) (mv:Moded γ v .data)
    (ha:Ty P Γ a B.xType) (ma:Moded γ a .data)
    (hr:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code v)):
    Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car
      (B.rPred L.code KY.code KP.code (B.pk_reader L.code KY.code KP.code (B.pk_part L.code KY.code KP.code (B.rel.packetReadProbe L.code KY.code KP.code v)) (B.obs.tagged L.code 0 a)))
      (B.pk_shiftPred L.code KY.code KP.code v)):=by
  have pr:=H.relFormed.packetReadProbe_typed KY KP hv mv
  have pv:=H.pk_part_typed KY KP pr.1 pr.2
  have ta:=H.tagged_typed 0 ha ma
  have px:=H.pk_reader_typed KY KP ⟨_,pv⟩ ⟨_,ta⟩
  have ir:=H.at_rPred_typed KY KP px.1 px.2
  have iv:=H.pk_shiftPred_typed KY KP hv mv
  apply H.relFormed.chan.predCmp_intro H.relFormed.probe.carSort H.relFormed.probe.carMode KY ir.1 ir.2 iv.1 iv.2
  intro Δ δ e x hx mx
  simp only [rPred_interp,SF.evalRen,List.map_cons,List.map_nil,pk_shiftPred,pk_reader,pk_part,RelC.packetReadProbe_ren,ObsC.tagged_ren]
  have hr':=hr.rename e
  simp only [RelC.at_extensional_ren] at hr'
  simpa only [rPred_interp,pk_shiftPred,pk_reader,pk_part,Setup.code_ren,QRoute.code,QRoute.rename,QuantC.rename,ProbeC.car_ren,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using
    (H.rename e).pk_slotAt (KY.rename e) (KP.rename e) (xPred_typed_ren (B:=B) e hv) (e.moded mv) hr'
      (x_typed_ren (B:=B) e ha) (e.moded ma)
      (by simpa only [ProbeC.car_ren,xType,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hx) mx
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
open SF
abbrev packetR:=show Clause [.v] (SF.propertyR:F S _) _ from
  carr (sbinaryF (spred srTest)) (cX (carr (sbinaryT v0) (carr (sev v1 (stag 2 v0)) (catom (sle (spred (sev v2 (stag 1 v0))) v0)))))
open PairC
abbrev Horn {J:Judg S} (_:Clause ks f J):=J
lemma principal (w:World S) (r:Datum w.P w.Γ w.γ w.B.predType)
    (i:Datum w.P w.Γ w.γ w.B.xPredType) (x:Datum w.P w.Γ w.γ w.B.xType)
    (ext:Prov w.P w.Γ w.γ (w.B.rel.at_extensional w.L.code w.Y.code w.Z.code i))
    (valid:Prov w.P w.Γ w.γ (w.B.rel.at_valid w.L.code w.Y.code w.Z.code x))
    (cmp:Prov w.P w.Γ w.γ (w.B.rel.chan.predCmp w.L.code w.Y.code w.B.rel.probe.car (w.B.rPred w.L.code w.Y.code w.Z.code r) i))
    (tag:∀ y:Datum w.P w.Γ w.γ w.B.xType,EquivF w.P w.Γ w.γ
      (w.B.ev r (w.B.obs.tagged w.L.code 2 y)) (w.B.rel.at_xCompare w.L.code w.Y.code w.Z.code x y)):
    Horn packetR w.P w.Γ w.γ (w.fr (w.args [r])) ↔ Prov w.P w.Γ w.γ (w.B.rel.at_le w.L.code w.Y.code w.Z.code i x):=by
  have R:=w.H.relFormed
  have t:=w.H.at_rPred_typed w.Y w.Z r.2.1 r.2.2
  have transport:=fun (y:Datum w.P w.Γ w.γ w.B.xType) => R.at_valid_elim w.Y w.Z y.2.1 y.2.2 t.1 t.2 i.2.1 i.2.2
  constructor
  . intro f
    have er:=(R.at_extensional_respect w.Y w.Z t.1 t.2 i.2.1 i.2.2 cmp).2.prove ext
    have self:=(tag x).2.prove (R.at_xCompare_refl w.Y w.Z x.2.1 x.2.2)
    exact (transport x valid cmp).1.prove (f er x x.2.1 x.2.2 valid self)
  . intro hx _ y hy my vy ty
    have xy:=(tag ⟨y,hy,my⟩).1.prove ty
    exact (transport ⟨y,hy,my⟩ vy cmp).2.prove ((R.at_xCompare_elim w.Y w.Z x.2.1 x.2.2 hy my i.2.1 i.2.2 xy).1.prove hx)
include H
set_option maxHeartbeats 800000 in
lemma pk_slot_R_equivalent {v x:Tm S}
    (hv:Ty P Γ v B.xPredType) (mv:Moded γ v .data)
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hr:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code v))
    (hu:Prov P Γ γ (B.rel.at_valid L.code KY.code KP.code x)):
    EquivF P Γ γ (B.at_propertyR L.code KY.code KP.code
      (B.pk_reader L.code KY.code KP.code (B.pk_part L.code KY.code KP.code (B.rel.packetReadProbe L.code KY.code KP.code v)) (B.obs.tagged L.code 0 x)))
      (B.rel.at_le L.code KY.code KP.code (B.pk_shiftPred L.code KY.code KP.code v) x):=by
  have pr:=H.relFormed.packetReadProbe_typed KY KP hv mv
  have pv:=H.pk_part_typed KY KP pr.1 pr.2
  have px:=H.pk_reader_typed KY KP ⟨_,pv⟩ ⟨_,H.tagged_typed 0 hx mx⟩
  have iv:=H.pk_shiftPred_typed KY KP hv mv
  let w:=World.mk H KY KP
  apply represent packetR w (a:=w.args [_]) ⟨px,trivial⟩ (H.relFormed.at_le_formula KY KP iv.1 iv.2 hx mx)
  intro Δ δ e
  let h:=H.rename e
  let Y:=KY.rename e
  let Z:=KP.rename e
  have vi:=xPred_typed_ren (B:=B) e hv
  have xi:=x_typed_ren (B:=B) e hx
  have er:=hr.rename e
  have va:=hu.rename e
  rw [RelC.at_extensional_ren] at er
  rw [RelC.at_valid_ren] at va
  have pr':=h.relFormed.packetReadProbe_typed Y Z vi (e.moded mv)
  have pv':=h.pk_part_typed Y Z pr'.1 pr'.2
  have px':=h.pk_reader_typed Y Z ⟨_,pv'⟩ ⟨_,h.tagged_typed 0 xi (e.moded mx)⟩
  have p:=principal (w.future e) ⟨_,px'⟩ ⟨_,h.pk_shiftPred_typed Y Z vi (e.moded mv)⟩ ⟨_,xi,e.moded mx⟩
    (h.pk_shiftPred_extensional Y Z vi (e.moded mv) er) va (h.pk_slot_pred_compare Y Z vi (e.moded mv) xi (e.moded mx) er)
    (fun y => h.pk_readSlot Y Z vi (e.moded mv) er xi (e.moded mx) y.2.1 y.2.2 true)
  change Horn packetR _ _ _ ((w.future e).fr ((w.future e).args [(B.pk_reader L.code KY.code KP.code (B.pk_part L.code KY.code KP.code ((B.rel.packetReadProbe L.code KY.code KP.code) v)) (B.obs.tagged L.code 0 x)).rename e.idx])) ↔ _
  simp only [pk_reader,pk_part,RelC.packetReadProbe_ren,ObsC.tagged_ren,RelC.at_le_ren,SF.evalRen,List.map_cons,List.map_nil]
  exact p
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
lemma pk_slotPredecessor {i x:Tm S}
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (he:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code i))
    (hu:Prov P Γ γ (B.rel.at_valid L.code KY.code KP.code x)):
    EquivF P Γ γ (B.rel.at_le L.code KY.code KP.code i (B.pk_delta L.code KY.code KP.code x))
      (B.rel.at_le L.code KY.code KP.code (B.pk_shiftPred L.code KY.code KP.code i) x):=by
  have pr:=H.relFormed.packetReadProbe_typed KY KP hi mi
  have tx:=H.tagged_typed 0 hx mx
  exact EquivF.trans
    (Graft.packetCut H KY KP ⟨_,pr⟩ ⟨_,tx⟩) (H.pk_slot_R_equivalent KY KP hi mi hx mx he hu)
end SpecC.Form
end
section
namespace ShiftModel
variable {S:Type} {P:Specification S} {C:ProfileSet S}
structure World (P:Specification S) (C:ProfileSet S) where
  Γ:Ctx S
  γ:Modes
  L:Setup P Γ γ C
  I:Set S
  J:Set S
  k:Set S
  p:Set S
  n:Set S
  g:Set S
  j:Set S
  h:Set S
  B:SpecC S
  H:B.Form L I J k p n g j h
  Y:L.Route j
  Z:L.Route h
end ShiftModel
namespace Witnesses
variable {S:Type} {P:Specification S}
lemma fromSimultaneous {Δ:List (S_wpc_barendregt_geuvers_klop.Expr S)} (hv:S_wpc_barendregt_geuvers_klop.ValidContext P Δ) (given:∀ I,FeasibleProfile P I -> HasWitness P Δ I):∃ Γ,ValidContext P Γ /\
    Nonempty (Witnesses P Γ (fun _ => .data)):=by
  classical
  have hw (I:Set S) (hI:FeasibleProfile P I):∃ T e:Tm S,T.AllData /\ e.AllData /\
      S_wpc_barendregt_geuvers_klop.Normal T.erase /\ SortAt P (Δ.map Tm.data) T I /\ Ty P (Δ.map Tm.data) e T:=
    by
      obtain ⟨T,e,hT,hs,he⟩:=given I hI
      exact ⟨_,_,Tm.data_allData T,Tm.data_allData e,by simpa only [Tm.erase_data] using hT,
        fun s h => Ty.data (hs s h),Ty.data he⟩
  let ty (I:Set S):Tm S:=if hi:FeasibleProfile P I then (hw I hi).choose else .var 0
  let val (I:Set S):Tm S:=if hi:FeasibleProfile P I then
    (hw I hi).choose_spec.choose else .var 0
  have hp (I:Set S) (hI:FeasibleProfile P I):
      (ty I).AllData /\ (val I).AllData /\ S_wpc_barendregt_geuvers_klop.Normal (ty I).erase /\
      SortAt P (Δ.map Tm.data) (ty I) I /\ Ty P (Δ.map Tm.data) (val I) (ty I):=by
    simpa only [ty,val,dif_pos hI] using (hw I hI).choose_spec.choose_spec
  exact ⟨(Δ.map Tm.data),ValidContext.data hv,⟨⟨ty,val,fun I hi => (hp I hi).1,
    fun I hi => (hp I hi).2.2.1,fun I hi => (hp I hi).2.2.2.1,
    fun I hi => (hp I hi).2.2.2.2,fun I hi => (hp I hi).1.wellModed,
    fun I hi => (hp I hi).2.1.wellModed⟩⟩⟩
end Witnesses
end
section
universe u
namespace SpecC
variable {S:Type u}
local instance:ProbeSem S:=packetSem
abbrev pk_part_ren (B:SpecC S) (l:LogC S) (y z:QuantC S) (v:Tm S) (ρ:Nat -> Nat):(B.pk_part l y z v).rename ρ = (B.rename ρ).pk_part (l.rename ρ) (y.rename ρ) (z.rename ρ) (v.rename ρ):=SF.evalRen B l y z [v] (.op SF.packetPart (.var (0:Fin 1))) ρ
lemma packetDeltaRen (B:SpecC S) (L:LogC S) (KY KP:QuantC S) (x:Tm S) (ρ:Nat -> Nat):
    (B.pk_delta L KY KP x).rename ρ = (B.rename ρ).pk_delta (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (x.rename ρ):=B.pk_delta_ren ..
lemma packetShiftRen (B:SpecC S) (L:LogC S) (KY KP:QuantC S) (v:Tm S) (ρ:Nat -> Nat):
    (B.pk_shiftPred L KY KP v).rename ρ = (B.rename ρ).pk_shiftPred (L.rename ρ) (KY.rename ρ) (KP.rename ρ) (v.rename ρ):=B.pk_shiftPred_ren ..
namespace Form
variable {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
include H
lemma packetPartCompare {i c y:Tm S} (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data) (hc:Ty P Γ c B.xPredType) (mc:Moded γ c .data) (hy:Ty P Γ y B.yType) (my:Moded γ y .data) (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car i c)):EquivF P Γ γ (B.ev (B.pk_part L.code KY.code KP.code (ProbeSem.act B.rel L.code KY.code KP.code i)) y) (B.ev (B.pk_part L.code KY.code KP.code (ProbeSem.act B.rel L.code KY.code KP.code c)) y):=by
  let R:=H.relFormed
  have p:=R.packetReadProbe_typed KY KP hi mi
  have p':=R.packetReadProbe_typed KY KP hc mc
  have q:=H.pk_part_typed KY KP p.1 p.2
  have q':=H.pk_part_typed KY KP p'.1 p'.2
  have r:=H.round_typed hy my
  have rr:=H.round_typed r.1 r.2
  have l:=H.pk_lift_typed KY KP rr.1 rr.2
  have fi:=R.chan.eval_formula R.probe.carSort R.probe.carMode hi mi l.1 l.2
  have fc:=R.chan.eval_formula R.probe.carSort R.probe.carMode hc mc l.1 l.2
  have cmp:=R.chan.predCmp_elim R.probe.carSort R.probe.carMode KY hi mi hc mc l.1 l.2 he
  have f:=H.ev_formula q.1 q.2 hy my
  exact f.equivalent_trans fc (H.ev_formula q'.1 q'.2 hy my) (f.equivalent_trans fi fc (SpecC.Graft.partTwice H KY KP ⟨i,hi,mi⟩ ⟨y,hy,my⟩) cmp) (SpecC.Graft.partTwice H KY KP ⟨c,hc,mc⟩ ⟨y,hy,my⟩).symm
end Form
end SpecC
end
section
namespace SpecC.SF
universe u
variable {S:Type u} [ProbeSem S]
lemma simulate {ks ls:List K} {f:F S ks.length} {g:F S ls.length} (c:Clause ks f J) (d:Clause ls g K') (w:World S) {a b}
    (ha:w.slots ks a) (hb:w.slots ls b) (p:atomJ f w.P w.Γ w.γ (w.fr a))
    (step:∀ Δ δ (e:Emb w.P w.Γ w.γ Δ δ),
      J w.P Δ δ ((w.fr a).ren e.idx) -> K' w.P Δ δ ((w.fr b).ren e.idx)):
    atomJ g w.P w.Γ w.γ (w.fr b):=
  d.build w hb fun Δ δ e => step Δ δ e ((adequate c w ha).1 p Δ δ e)
abbrev simOne {f g:F S 1} (c:Clause [k] f J) (d:Clause [l] g K') (w:World S)
    {x y} (hx:w.tm k x) (hy:w.tm l y):=
  simulate c d w (a:=w.args [x]) (b:=w.args [y]) ⟨hx,trivial⟩ ⟨hy,trivial⟩
end SpecC.SF
end
section
namespace SpecC
universe u
variable {S:Type u} {P:Specification S}
local instance:ProbeSem S:=packetSem
variable (B:SpecC S)
namespace SF
def qStep:F S 2:=.imp (.binary false (.var 0)) (.imp (.le (.var 0) (.var 1)) (.test (.var 0) (delta (.var 1))))
def indStepN (n:Nat):F S (n+2):=.imp (.binary true (.var 0)) (.imp (.le (.var 1) (.var 0)) (.test (.var 1) (.var 0)))
abbrev indStep:F S 2:=indStepN 0
lemma sdelta (da:TermJdg ks a .x):TermJdg ks (delta a:F S _) .x:=
  fun w _ d => w.H.pk_delta_typed w.Y w.Z (da w d).1 (da w d).2
lemma sqStep:Fm [.i,.x] (qStep:F S _):=simp (sbinaryF v0) (simp (sle v0 v1) (stest v0 (sdelta v1)))
lemma sindStep (ks:List K):Fm (.x::.i::ks) (indStepN ks.length:F S _):=simp (sbinaryT v0) (simp (sle v1 v0) (stest v1 v0))
lemma sind:Fm [.x,.i] (indStep:F S _):=sindStep []
abbrev cq:=show Clause [.x] (.allP (qStep):F S _) _ from
  cP (carr (sbinaryF v0) (carr (sle v0 v1) (catom (stest v0 (sdelta v1)))))
abbrev ci:=show Clause [.i] (.allX indStep:F S _) _ from
  cX (carr (sbinaryT v0) (carr (sle v1 v0) (catom (stest v1 v0))))
end SF
def gen_diagonalQ (L:LogC S) (KY KP:QuantC S) (i:Tm S):=SF.eval B L KY KP [i] (.allP (SF.qStep))
def gen_diagonalPred (L:LogC S) (KY KP:QuantC S):=SF.eval B L KY KP [] (.pred (.neg (.allP (SF.qStep))))
def gen_induction (L:LogC S) (KY KP:QuantC S) (i:Tm S):=SF.eval B L KY KP [i] (.allX SF.indStep)
open SF
namespace Form
lemma fiberCut {a b c:Tm S} (u:EquivF P Γ γ a b) (v:EquivF P Γ γ b c):EquivF P Γ γ a c:=u.trans v
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
abbrev gen_diagonalQ_formula:=@F1 _ _ _ _ (sallP sqStep) ((World.mk H KY KP))
lemma gen_diagonalQ_elim {x i:Tm S}
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (hp:Prov P Γ γ (B.gen_diagonalQ L.code KY.code KP.code x))
    (he:Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code i))
    (ht:Prov P Γ γ (B.rel.at_le L.code KY.code KP.code i x)):
    Prov P Γ γ (B.rel.chan.eval B.rel.probe.car i (B.pk_delta L.code KY.code KP.code x)):=by
  exact useOne cq ((World.mk H KY KP)) ⟨hx,mx⟩ hp i hi mi he ht
abbrev gen_diagonalPred_typed:=@T0 _ _ _ _ (spred (sneg (sallP sqStep))) ((World.mk H KY KP))
end
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma carryQ {x y:Tm S}
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hy:Ty P Γ y B.xType) (my:Moded γ y .data)
    (he:Prov P Γ γ (B.rel.at_xCompare L.code KY.code KP.code x y)):
    Prov P Γ γ (B.gen_diagonalQ L.code KY.code KP.code x) -> Prov P Γ γ (B.gen_diagonalQ L.code KY.code KP.code y):=by
  intro p
  apply simOne cq cq ((World.mk H KY KP)) ⟨hx,mx⟩ ⟨hy,my⟩ p
  intro Δ δ e use i hi mi ext le
  let h:=H.rename e
  let Y:=KY.rename e
  let Z:=KP.rename e
  have xt:=x_typed_ren (B:=B) e hx
  have yt:=x_typed_ren (B:=B) e hy
  have c:=he.rename e
  rw [RelC.at_xCompare_ren] at c
  have dx:=h.pk_delta_typed Y Z xt (e.moded mx)
  have dy:=h.pk_delta_typed Y Z yt (e.moded my)
  have lifts:=h.pk_delta_congr Y Z xt (e.moded mx) yt (e.moded my) c
  apply (h.relFormed.at_extensional_elim Y Z hi mi dx.1 dx.2 dy.1 dy.2 ext lifts).1.prove
  exact use i hi mi ext ((h.relFormed.at_xCompare_elim Y Z xt (e.moded mx) yt (e.moded my) hi mi c).2.prove le)
lemma gen_diagonalQ_respect {x y:Tm S}
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hy:Ty P Γ y B.xType) (my:Moded γ y .data)
    (he:Prov P Γ γ (B.rel.at_xCompare L.code KY.code KP.code x y)):
    EquivF P Γ γ (B.gen_diagonalQ L.code KY.code KP.code x) (B.gen_diagonalQ L.code KY.code KP.code y):=by
  apply (H.gen_diagonalQ_formula KY KP hx mx).equivalent_of_future (H.gen_diagonalQ_formula KY KP hy my)
  all_goals
    intro Δ δ e p
    simp only [gen_diagonalQ,SF.evalRen,List.map_cons,List.map_nil] at p ⊢
    have xt:=x_typed_ren (B:=B) e hx
    have yt:=x_typed_ren (B:=B) e hy
    have c:=he.rename e
    rw [RelC.at_xCompare_ren] at c
  . exact carryQ (H.rename e) (KY.rename e) (KP.rename e) xt (e.moded mx) yt (e.moded my) c p
  . exact carryQ (H.rename e) (KY.rename e) (KP.rename e) yt (e.moded my) xt (e.moded mx)
      ((H.rename e).relFormed.at_xCompare_symm (KY.rename e) (KP.rename e) xt (e.moded mx) yt (e.moded my) c) p
end
section
variable {Γ:Ctx S} {γ:Modes} {C:ProfileSet S}
    {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (KY:L.Route j)
    (KP:L.Route h)
include H
lemma diagonalStable:Stable (ks:=[]) ((World.mk H KY KP)) [] (.neg (.allP (SF.qStep))):=
  fun {_ _} hx hy e => L.neg_equivalent (H.gen_diagonalQ_formula KY KP hx.1 hx.2)
    (H.gen_diagonalQ_formula KY KP hy.1 hy.2) (H.gen_diagonalQ_respect KY KP hx.1 hx.2 hy.1 hy.2 e)
lemma gen_diagonalPred_exact {x:Tm S}
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):
    EquivF P Γ γ (B.rel.chan.eval B.rel.probe.car (B.gen_diagonalPred L.code KY.code KP.code) x)
      (L.neg (B.gen_diagonalQ L.code KY.code KP.code x)):=((descend (sneg (sallP sqStep)) ((World.mk H KY KP)) (xs:=[]) trivial (diagonalStable H KY KP)) ⟨hx,mx⟩).1
lemma gen_diagonalPred_extensional
   :
    Prov P Γ γ (B.rel.at_extensional L.code KY.code KP.code (B.gen_diagonalPred L.code KY.code KP.code)):=
  descendExt (sneg (sallP sqStep)) ((World.mk H KY KP)) (xs:=[]) trivial fun _ _ e => diagonalStable (H.rename e) (KY.rename e) (KP.rename e)
abbrev gen_induction_formula:=@F1 _ _ _ _ (sallX sind) ((World.mk H KY KP))
lemma gen_induction_elim {i x:Tm S}
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (hx:Ty P Γ x B.xType) (mx:Moded γ x .data)
    (hp:Prov P Γ γ (B.gen_induction L.code KY.code KP.code i))
    (hu:Prov P Γ γ (B.rel.at_valid L.code KY.code KP.code x))
    (ht:Prov P Γ γ (B.rel.at_le L.code KY.code KP.code i x)):
    Prov P Γ γ (B.rel.chan.eval B.rel.probe.car i x):=by
  exact useOne ci ((World.mk H KY KP)) ⟨hi,mi⟩ hp x hx mx hu ht
end
end Form
end SpecC
end
section
namespace GenLaws
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
    {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
    (H:B.Form L I J k p n g j h) (Y:L.Route j)
    (Z:L.Route h)
local instance:ProbeSem S:=packetSem
open SpecC SpecC.Form
abbrev Point (P:Specification S) (Γ:Ctx S) (γ:Modes) (T:Tm S):={x:Tm S // Ty P Γ x T /\ Moded γ x .data}
def gen_delta (x:Point P Γ γ B.xType):Point P Γ γ B.xType:=⟨_,H.pk_delta_typed Y Z x.2.1 x.2.2⟩
abbrev shiftBeta (i:Point P Γ γ B.xPredType) (he:Prov P Γ γ (B.rel.at_extensional L.code Y.code Z.code i)) (x:Point P Γ γ B.xType):=H.pk_shiftPred_exact Y Z i.2.1 i.2.2 x.2.1 x.2.2 he
abbrev negBeta (x:Point P Γ γ B.xType):=H.gen_diagonalPred_exact Y Z x.2.1 x.2.2
include H
lemma buildQ (x:Point P Γ γ B.xType)
    (m:∀ Δ δ (e:Emb P Γ γ Δ δ) (i:Point P Δ δ (B.rename e.idx).xPredType),
      let b:=B.rename e.idx; let l:=(L.rename e).code; let y:=(Y.rename e).code; let z:=(Z.rename e).code
      Prov P Δ δ (b.rel.at_extensional l y z i) -> Prov P Δ δ (b.rel.at_le l y z i (x.val.rename e.idx)) ->
      Prov P Δ δ (b.rel.chan.eval b.rel.probe.car i (b.pk_delta l y z (x.val.rename e.idx)))):
    Prov P Γ γ (B.gen_diagonalQ L.code Y.code Z.code x):=by
  exact (SF.one SF.cq (SF.World.mk H Y Z) x.2).2 (fun Δ δ e i hi mi => m Δ δ e ⟨i,hi,mi⟩)
lemma shiftInd {i:Tm S} (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (valid:∀ Δ δ (e:Emb P Γ γ Δ δ) (x:Point P Δ δ (B.rename e.idx).xType),
      let b:=B.rename e.idx; let l:=(L.rename e).code; let y:=(Y.rename e).code; let z:=(Z.rename e).code
      Prov P Δ δ (b.rel.at_valid l y z (b.pk_delta l y z x)))
    (he:Prov P Γ γ (B.rel.at_extensional L.code Y.code Z.code i)) (ha:Prov P Γ γ (B.gen_induction L.code Y.code Z.code i)):
    Prov P Γ γ (B.gen_induction L.code Y.code Z.code (B.pk_shiftPred L.code Y.code Z.code i)):=by
  have si:=H.pk_shiftPred_typed Y Z hi mi
  apply SF.simOne SF.ci SF.ci (SF.World.mk H Y Z) ⟨hi,mi⟩ si ha
  intro Δ δ e use t ht₀ mt hu ht
  let x:Point P Δ δ (B.rename e.idx).xType:=⟨t,ht₀,mt⟩
  have h:=H.rename e
  have he':=he.rename e
  rw [RelC.at_extensional_ren] at he'
  change Prov _ _ _ ((B.rename _).rel.at_le _ _ _ ((B.pk_shiftPred _ _ _ i).rename e.idx) t) at ht
  change Prov _ _ _ ((B.rename _).rel.chan.eval _ ((B.pk_shiftPred _ _ _ i).rename e.idx) t)
  rw [packetShiftRen] at ht ⊢
  let i':Point P Δ δ (B.rename e.idx).xPredType:=⟨_,xPred_typed_ren (B:=B) e hi,e.moded mi⟩
  let dx:=gen_delta h (Y.rename e) (Z.rename e) x
  apply (shiftBeta h (Y.rename e) (Z.rename e) i' he' x).2.prove
  exact use dx dx.2.1 dx.2.2 (valid Δ δ e x)
    ((h.pk_slotPredecessor (Y.rename e) (Z.rename e) i'.2.1 i'.2.2 x.2.1 x.2.2 he' hu).2.prove ht)
lemma pushQ (x:Point P Γ γ B.xType)
    (hu:Prov P Γ γ (B.rel.at_valid L.code Y.code Z.code x))
    (hq:Prov P Γ γ (B.gen_diagonalQ L.code Y.code Z.code x)):
    Prov P Γ γ (B.gen_diagonalQ L.code Y.code Z.code (B.pk_delta L.code Y.code Z.code x)):=by
  apply SF.simOne SF.cq SF.cq (SF.World.mk H Y Z) x.2 (gen_delta H Y Z x).2 hq
  intro Δ δ e use t tt mt he ht
  let i:Point P Δ δ (B.rename e.idx).xPredType:=⟨t,tt,mt⟩
  let h:=H.rename e
  let y:=Y.rename e
  let z:=Z.rename e
  let x':Point P Δ δ (B.rename e.idx).xType:=⟨_,x_typed_ren (B:=B) e x.2.1,e.moded x.2.2⟩
  have u:=hu.rename e
  rw [RelC.at_valid_ren] at u
  change Prov _ _ _ ((B.rename _).rel.at_le _ _ _ t ((B.pk_delta _ _ _ x).rename e.idx)) at ht
  change Prov _ _ _ ((B.rename _).rel.chan.eval _ t ((B.rename _).pk_delta _ _ _ ((B.pk_delta _ _ _ x).rename e.idx)))
  rw [packetDeltaRen] at ht ⊢
  have si:=h.pk_shiftPred_typed y z i.2.1 i.2.2
  apply (shiftBeta h y z i he (gen_delta h y z x')).1.prove
  exact use _ si.1 si.2 (h.pk_shiftPred_extensional y z i.2.1 i.2.2 he) ((h.pk_slotPredecessor y z i.2.1 i.2.2 x'.2.1 x'.2.2 he u).1.prove ht)
open SF in
abbrev np:F S 1:=.pred (.neg (.allP (.imp (.binary false (.var 0)) (.imp (.le (.var 0) (.var 1)) (.test (.var 0) (delta (.var 1)))))))
open SF in
omit H in
lemma negative:Clause [.x] (.test np (.var 0):F S 1) (fun P Γ γ t =>
    Prov P Γ γ (t.b.gen_diagonalQ t.l t.y t.k (t.slot 0)) -> Prov P Γ γ t.l.bottom):=by
  refine ⟨stest (spred (sneg (sallP (simp (sbinaryF v0) (simp (sle v0 v1) (stest v0 (sdelta v1))))))) v0,?_,?_⟩
  . intro w a d h q
    exact w.L.imp_elim (w.H.gen_diagonalQ_formula w.Y w.Z d.1.1 d.1.2) w.L.bottom_formula ((w.H.gen_diagonalPred_exact w.Y w.Z d.1.1 d.1.2).1.prove h) q
  . intro w a d h
    apply (w.H.gen_diagonalPred_exact w.Y w.Z d.1.1 d.1.2).2.prove
    apply w.L.imp_intro_future (w.H.gen_diagonalQ_formula w.Y w.Z d.1.1 d.1.2) w.L.bottom_formula
    intro Δ δ e q
    simp only [SF.evalRen,List.map_cons,List.map_nil] at q
    exact h Δ δ e q
open SF in
lemma negInd:Prov P Γ γ (B.gen_induction L.code Y.code Z.code (B.gen_diagonalPred L.code Y.code Z.code)):=by
  let w:=World.mk H Y Z
  have di:TermJdg [.x] (np:F S 1) .i:=fun u _ _ => u.H.gen_diagonalPred_typed u.Y u.Z
  have rule:=cX (carr (sbinaryT v0) (carr (sle di v0) negative))
  have r:=rule.build w (a:=w.args []) trivial
  let i:=B.gen_diagonalPred L.code Y.code Z.code
  let b:=B.rename Nat.succ
  let l:=L.code.rename Nat.succ
  change Prov _ _ _ (Y.code.all _ (l.imp _ (l.imp (b.rel.at_le _ _ _ (i.rename Nat.succ) (.var 0)) (b.rel.chan.eval _ (i.rename Nat.succ) (.var 0)))))
  simp only [i,gen_diagonalPred,SF.evalRen,List.map_nil]
  apply r
  intro Δ δ e t tt mt hu ht hq
  let u:=w.future e
  let x:Point P Δ δ u.B.xType:=⟨t,tt,mt⟩
  let dx:=gen_delta u.H u.Y u.Z x
  have iv:=u.H.gen_diagonalPred_typed u.Y u.Z
  have no:=(negBeta u.H u.Y u.Z dx).1.prove (u.H.gen_diagonalQ_elim u.Y u.Z tt mt iv.1 iv.2 hq (u.H.gen_diagonalPred_extensional u.Y u.Z) ht)
  exact u.L.imp_elim (u.H.gen_diagonalQ_formula u.Y u.Z dx.2.1 dx.2.2) u.L.bottom_formula no (pushQ u.H u.Y u.Z x hu hq)
end GenLaws
end
section
namespace SpecC
universe u
variable {S:Type u} (B:SpecC S)
local instance:ProbeSem S:=packetSem
namespace SF
def packetShift:Unary S:=⟨pk_shiftPred,pk_shiftPred_sub⟩
def fiberCase:F S 2:=.imp (.binary false (.var 0)) (.imp (.baseCmp (.op packetPart (.var 1)) (.op packetPart (.act (.var 0)))) (.letE (.op packetShift (.var 0)) (.allX (indStepN 2))))
end SF
def gen_fiber (L:LogC S) (KY KP:QuantC S) (i:Tm S):=SF.eval B L KY KP [i] (.allP SF.fiberCase)
def gen_fiberLam (L:LogC S) (KY KP:QuantC S):=SF.body B L KY KP [] (.allP SF.fiberCase)
def gen_fiberWF (L:LogC S) (KY KP:QuantC S):=SF.eval B L KY KP [] (.build (.allP SF.fiberCase))
abbrev gen_fiberWF_ren (L:LogC S) (KY KP:QuantC S) (ρ:Nat -> Nat):
    (B.gen_fiberWF L KY KP).rename ρ = (B.rename ρ).gen_fiberWF (L.rename ρ) (KY.rename ρ) (KP.rename ρ):=SF.evalRen B L KY KP [] _ ρ
end SpecC
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
open SF
lemma spart (da:TermJdg ks a .raw):TermJdg ks (.op packetPart a:F S _) .v:=
  fun w _ d => w.H.pk_part_typed w.Y w.Z (da w d).1 (da w d).2
lemma sshift (da:TermJdg ks a .i):TermJdg ks (.op packetShift a:F S _) .i:=
  fun w _ d => w.H.pk_shiftPred_typed w.Y w.Z (da w d).1 (da w d).2
lemma scmp (df:TermJdg ks f .v) (dg:TermJdg ks u .v):Fm ks (.baseCmp f u:F S _):=
  fun w _ d => w.H.predCmp_formula w.Y (df w d).1 (df w d).2 (dg w d).1 (dg w d).2
abbrev cfiber:=show Clause [.raw] (.allP fiberCase:F S _) _ from
  cP (carr (sbinaryF v0) (carr (scmp (spart v1) (spart (sact v0))) (catom (slet (sshift v0) (sallX (sindStep [.i,.raw]))))))
lemma sfiber:Fm [.i,.raw] (fiberCase:F S _):=
  SF.simp (sbinaryF v0) (SF.simp (scmp (spart v1) (spart (sact v0))) (slet (sshift v0) (sallX (sindStep [.i,.raw]))))
include H
abbrev gen_fiber_formula:=@F1 _ _ _ _ (sallP sfiber) ((World.mk H KY KP))
abbrev gen_fiberLam_family:=@B0 _ _ _ _ (sallP sfiber) ((World.mk H KY KP))
lemma gen_fiberWF_typed:Ty P Γ (B.gen_fiberWF L.code KY.code KP.code) B.xType /\ Moded γ (B.gen_fiberWF L.code KY.code KP.code) .data:=
  (H.relFormed.chan.logical.sound H.relFormed.probe.carSort H.relFormed.probe.carMode).1 _ (H.gen_fiberLam_family KY KP)
lemma gen_fiberWF_primitive_evaluation {v:Tm S}
    (hv:Ty P Γ v B.rel.probe.car) (mv:Moded γ v .data):
    EquivF P Γ γ (B.rel.logical.observe B.rel.probe.car (B.gen_fiberWF L.code KY.code KP.code) v)
      (B.gen_fiber L.code KY.code KP.code v):=by
  have he:=H.relFormed.chan.logical.cancellation H.relFormed.probe.carSort H.relFormed.probe.carMode (H.gen_fiberLam_family KY KP) ⟨hv,mv⟩
  simp only [RelC.chan,DWrap.cancelFormula,ite_true,gen_fiberLam,SF.bodyOpen] at he
  exact he
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
abbrev probePartSort {v:Tm S} (t:Ty P Γ v B.xPredType) (m:Moded γ v .data):=
  let d:=(packetSem (S:=S)).typed H.relFormed KY KP t m
  H.pk_part_typed KY KP d.1 d.2
lemma gen_induction_respect {v c:Tm S}
    (hv:Ty P Γ v B.xPredType) (mv:Moded γ v .data)
    (hc:Ty P Γ c B.xPredType) (mc:Moded γ c .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car v c)):
    EquivF P Γ γ (B.gen_induction L.code KY.code KP.code v) (B.gen_induction L.code KY.code KP.code c):=by
  let w:=SF.World.mk H KY KP
  apply SF.clauseCongr SF.ci w (a:=w.args [v]) (b:=w.args [c]) ⟨⟨hv,mv⟩,trivial⟩ ⟨⟨hc,mc⟩,trivial⟩
  intro Δ δ e
  let r:=(H.rename e).relFormed
  have compareVC:=xComparison_ren (B:=B) KY e he
  have vt:=xPred_typed_ren (B:=B) e hv
  have ct:=xPred_typed_ren (B:=B) e hc
  apply forall_congr'; intro x
  apply forall_congr'; intro hx
  apply forall_congr'; intro mx
  apply forall_congr'; intro hu
  have rel:=r.at_valid_elim (KY.rename e) (KP.rename e) hx mx vt (e.moded mv) ct (e.moded mc) hu compareVC
  have ev:=r.chan.predCmp_elim r.probe.carSort r.probe.carMode (KY.rename e) vt (e.moded mv) ct (e.moded mc) hx mx compareVC
  exact imp_congr ⟨rel.1.prove,rel.2.prove⟩ ⟨ev.1.prove,ev.2.prove⟩
lemma gen_part_probe_compare {i c:Tm S}
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (hc:Ty P Γ c B.xPredType) (mc:Moded γ c .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car i c)):
    Prov P Γ γ (B.predCmp L.code KY.code (B.pk_part L.code KY.code KP.code (ProbeSem.act B.rel L.code KY.code KP.code i))
      (B.pk_part L.code KY.code KP.code (ProbeSem.act B.rel L.code KY.code KP.code c))):=by
  have hp:=H.probePartSort KY KP hi mi
  have hp':=H.probePartSort KY KP hc mc
  apply H.comparison_intro KY hp.1 hp.2 hp'.1 hp'.2
  intro Δ δ e y hy my
  simp only [pk_part_ren,ProbeSem.ren,rel_ren]
  have he':=xComparison_ren (B:=B) KY e he
  exact (H.rename e).packetPartCompare (KY.rename e) (KP.rename e)
    (xPred_typed_ren e hi) (e.moded mi) (xPred_typed_ren e hc) (e.moded mc) hy my he'
lemma gen_fiberShiftAt {i c:Tm S} (it:Ty P Γ i B.xPredType) (im:Moded γ i .data) (ct:Ty P Γ c B.xPredType) (cm:Moded γ c .data)
    (ei:Prov P Γ γ ((B.rel.at_extensional L.code KY.code KP.code) i)) (ec:Prov P Γ γ ((B.rel.at_extensional L.code KY.code KP.code) c)) (g:Prov P Γ γ ((B.predCmp L.code KY.code) ((fun i => (B.pk_part L.code KY.code KP.code) ((ProbeSem.act B.rel L.code KY.code KP.code) i)) i) ((fun i => (B.pk_part L.code KY.code KP.code) ((ProbeSem.act B.rel L.code KY.code KP.code) i)) c)))
    {x:Tm S} (hx:Ty P Γ x B.xType) (mx:Moded γ x .data):EquivF P Γ γ ((B.rel.chan.eval B.rel.probe.car) ((B.pk_shiftPred L.code KY.code KP.code) i) x) ((B.rel.chan.eval B.rel.probe.car) ((B.pk_shiftPred L.code KY.code KP.code) c) x):=by
  have t:=H.tagged_typed 0 hx mx
  have tag {v} (h:Ty P Γ v B.xPredType) (m:Moded γ v .data) (ex:Prov P Γ γ ((B.rel.at_extensional L.code KY.code KP.code) v)):=
    fiberCut (H.pk_shiftPred_exact KY KP h m hx mx ex) (H.pk_partLift KY KP h m ex (H.tagged_typed 0 hx mx).1 (H.tagged_typed 0 hx mx).2).symm
  have a:=H.probePartSort KY KP it im
  have b:=H.probePartSort KY KP ct cm
  exact fiberCut (tag it im ei) (fiberCut (H.ev_compare KY a.1 a.2 b.1 b.2 t.1 t.2 g) (tag ct cm ec).symm)
lemma gen_fiberShift {i c:Tm S} (it:Ty P Γ i B.xPredType) (im:Moded γ i .data) (ct:Ty P Γ c B.xPredType) (cm:Moded γ c .data)
    (ei:Prov P Γ γ ((B.rel.at_extensional L.code KY.code KP.code) i)) (ec:Prov P Γ γ ((B.rel.at_extensional L.code KY.code KP.code) c)) (g:Prov P Γ γ ((B.predCmp L.code KY.code) ((fun i => (B.pk_part L.code KY.code KP.code) ((ProbeSem.act B.rel L.code KY.code KP.code) i)) i) ((fun i => (B.pk_part L.code KY.code KP.code) ((ProbeSem.act B.rel L.code KY.code KP.code) i)) c))):EquivF P Γ γ ((B.gen_induction L.code KY.code KP.code) ((B.pk_shiftPred L.code KY.code KP.code) i)) ((B.gen_induction L.code KY.code KP.code) ((B.pk_shiftPred L.code KY.code KP.code) c)):=by
  have si:=H.pk_shiftPred_typed KY KP it im
  have sc:=H.pk_shiftPred_typed KY KP ct cm
  apply H.gen_induction_respect KY KP si.1 si.2 sc.1 sc.2
  apply H.relFormed.chan.predCmp_intro H.relFormed.probe.carSort H.relFormed.probe.carMode KY si.1 si.2 sc.1 sc.2
  intro Δ δ e x hx mx
  have ei':=ei.rename e
  have ec':=ec.rename e
  have g':=g.rename e
  simp only [RelC.at_extensional_ren] at ei' ec'
  simp only [predCmp_ren,pk_part_ren,ProbeSem.ren] at g'
  simp only [SF.evalRen,List.map_cons,List.map_nil,ProbeC.car_ren]
  exact (H.rename e).gen_fiberShiftAt (KY.rename e) (KP.rename e) (xPred_typed_ren (B:=B) e it) (e.moded im) (xPred_typed_ren (B:=B) e ct) (e.moded cm) ei' ec' g' (by simpa only [ProbeC.car_ren,xType,SpecC.rename,rel,ObsC.rename,RelC.chan,RelC.rename,ChanC.rename,ProbeC.rename] using hx) mx
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
lemma gen_fiberDecode {i:Tm S} (it:Ty P Γ i B.xPredType) (im:Moded γ i .data) (ei:Prov P Γ γ ((B.rel.at_extensional L.code KY.code KP.code) i)):EquivF P Γ γ (B.rel.at_le L.code KY.code KP.code i (B.gen_fiberWF L.code KY.code KP.code)) ((B.gen_induction L.code KY.code KP.code) ((B.pk_shiftPred L.code KY.code KP.code) i)):=by
  have p:=(packetSem (S:=S)).typed H.relFormed KY KP it im
  have s:=H.pk_shiftPred_typed KY KP it im
  have f:=H.gen_fiber_formula KY KP p.1 p.2
  have h:=H.gen_induction_formula KY KP s.1 s.2
  apply EquivF.trans (H.gen_fiberWF_primitive_evaluation KY KP p.1 p.2)
  let w:=SF.World.mk H KY KP
  apply SF.represent cfiber w (a:=w.args [(ProbeSem.act B.rel L.code KY.code KP.code) i]) ⟨p,trivial⟩ h
  intro Δ δ e
  let k:=H.rename e
  let y:=KY.rename e
  let z:=KP.rename e
  have it':=xPred_typed_ren (B:=B) e it
  have ex:=ei.rename e
  rw [RelC.at_extensional_ren] at ex
  simp only [SF.evalRen,List.map_cons,List.map_nil,packetShiftRen]
  constructor
  . intro use
    have d:=k.probePartSort y z it' (e.moded im)
    apply use _ it' (e.moded im) ex
    change Prov _ _ _ ((B.rename _).predCmp _ _ ((B.rename _).pk_part _ _ _ (((ProbeSem.act B.rel L.code KY.code KP.code) i).rename _)) _)
    rw [ProbeSem.ren]; exact k.comparison_refl y d.1 d.2
  . intro v c ct cm ec gc
    change Prov _ _ _ ((B.rename _).predCmp _ _ ((B.rename _).pk_part _ _ _ (((ProbeSem.act B.rel L.code KY.code KP.code) i).rename _)) _) at gc
    rw [ProbeSem.ren] at gc
    exact (k.gen_fiberShift y z it' (e.moded im) ct cm ex ec gc).1.prove v
end SpecC.Form
end
section
namespace SpecC.Form
universe u
variable {S:Type u} {P:Specification S} {Γ:Ctx S} {γ:Modes}
  {C:ProfileSet S} {L:Setup P Γ γ C} {I J k p n g j h:Set S} {B:SpecC S}
  (H:B.Form L I J k p n g j h) (KY:L.Route j)
  (KP:L.Route h)
local instance:ProbeSem S:=packetSem
include H
omit H in
lemma guardRead (w:SF.World S) {a b z} (p:SF.Compared w a b) (dz:w.tm .v z):
    Prov w.P w.Γ w.γ (w.B.predCmp w.L.code w.Y.code a z) ↔ Prov w.P w.Γ w.γ (w.B.predCmp w.L.code w.Y.code b z):=by
  have law {a b} (da:w.tm .v a) (db:w.tm .v b):=w.H.comparison_intro w.Y da.1 da.2 db.1 db.2
  have read {a b} (q:SF.Compared w a b) {Δ δ} (e:Emb w.P w.Γ w.γ Δ δ) {x} (dx:(w.future e).tm .y x):=(q.future e).read dx
  constructor <;> intro g
  . exact law p.right dz fun _ _ e _ hy my => (read p e ⟨hy,my⟩).symm.trans (read ⟨p.left,dz,g⟩ e ⟨hy,my⟩)
  . exact law p.left dz fun _ _ e _ hy my => (read p e ⟨hy,my⟩).trans (read ⟨p.right,dz,g⟩ e ⟨hy,my⟩)
lemma gen_fiberCongr {i c:Tm S} (it:Ty P Γ i B.rel.probe.car) (im:Moded γ i .data) (ct:Ty P Γ c B.rel.probe.car) (cm:Moded γ c .data)
 (g:Prov P Γ γ ((B.predCmp L.code KY.code) ((B.pk_part L.code KY.code KP.code) i) ((B.pk_part L.code KY.code KP.code) c))):EquivF P Γ γ (B.gen_fiber L.code KY.code KP.code i) (B.gen_fiber L.code KY.code KP.code c):=by
  let w:=SF.World.mk H KY KP
  have pi:w.tm .raw i:=⟨it,im⟩
  have pc:w.tm .raw c:=⟨ct,cm⟩
  apply SF.clauseCongr cfiber w (a:=w.args [i]) (b:=w.args [c]) ⟨pi,trivial⟩ ⟨pc,trivial⟩
  intro Δ δ e
  let h:=H.rename e
  let y:=KY.rename e
  let k:=KP.rename e
  have part {x} (d:w.tm .raw x):=h.pk_part_typed y k (by change Ty _ _ _ (SF.K.raw.ty (B.rename e.idx)); rw [← SF.tyRen]; exact e.typing d.1) (e.moded d.2)
  have ge:=comparison_ren KY e g
  simp only [pk_part_ren] at ge
  apply forall_congr'; intro z
  apply forall_congr'; intro zt
  apply forall_congr'; intro zm
  apply forall_congr'; intro ez
  exact imp_congr (guardRead (w.future e) ⟨part pi,part pc,ge⟩ (h.probePartSort y k zt zm)) Iff.rfl
lemma gen_fiberWF_le_congr {i c:Tm S}
    (hi:Ty P Γ i B.xPredType) (mi:Moded γ i .data)
    (hc:Ty P Γ c B.xPredType) (mc:Moded γ c .data)
    (he:Prov P Γ γ (B.rel.chan.predCmp L.code KY.code B.rel.probe.car i c)):
    EquivF P Γ γ (B.rel.at_le L.code KY.code KP.code i (B.gen_fiberWF L.code KY.code KP.code))
      (B.rel.at_le L.code KY.code KP.code c (B.gen_fiberWF L.code KY.code KP.code)):=by
  have zi:=(packetSem (S:=S)).typed H.relFormed KY KP hi mi
  have zc:=(packetSem (S:=S)).typed H.relFormed KY KP hc mc
  exact fiberCut (H.gen_fiberWF_primitive_evaluation KY KP zi.1 zi.2) (fiberCut
    (H.gen_fiberCongr KY KP zi.1 zi.2 zc.1 zc.2 (H.gen_part_probe_compare KY KP hi mi hc mc he))
    (H.gen_fiberWF_primitive_evaluation KY KP zc.1 zc.2).symm)
lemma gen_fiberWF_valid:
    Prov P Γ γ (B.rel.at_valid L.code KY.code KP.code (B.gen_fiberWF L.code KY.code KP.code)):=by
  apply H.relFormed.write₂ KY KP true (H.gen_fiberWF_typed KY KP)
  intro Δ δ e i c hi hc _ he
  change EquivF _ _ _ ((B.rename e.idx).rel.at_le _ _ _ i ((B.gen_fiberWF L.code KY.code KP.code).rename e.idx)) ((B.rename e.idx).rel.at_le _ _ _ c ((B.gen_fiberWF L.code KY.code KP.code).rename e.idx))
  simp only [gen_fiberWF,SF.evalRen,List.map_nil]
  exact (H.rename e).gen_fiberWF_le_congr (KY.rename e) (KP.rename e) hi.1 hi.2 hc.1 hc.2 he
end SpecC.Form
end
section
namespace GenModel
variable {S:Type} {P:Specification S} {C:ProfileSet S}
local instance:ProbeSem S:=packetSem
structure Index {S:Type} (P:Specification S) (C:ProfileSet S) extends ShiftModel.World P C where
  t:Tm S
  typed:Ty P Γ t B.xPredType
  mode:Moded γ t .data
  extensional:Prov P Γ γ (B.rel.at_extensional L.code Y.code Z.code t)
namespace Origin
variable (w:ShiftModel.World P C)
def diag:Index P C:=⟨w,_,(w.H.gen_diagonalPred_typed w.Y w.Z).1,(w.H.gen_diagonalPred_typed w.Y w.Z).2,w.H.gen_diagonalPred_extensional w.Y w.Z⟩
end Origin
namespace Index
variable (u:Index P C)
def shift:Index P C:=⟨u.toWorld,_,(u.H.pk_shiftPred_typed u.Y u.Z u.typed u.mode).1,(u.H.pk_shiftPred_typed u.Y u.Z u.typed u.mode).2,u.H.pk_shiftPred_extensional u.Y u.Z u.typed u.mode u.extensional⟩
def a:=Prov P u.Γ u.γ (u.B.gen_induction u.L.code u.Y.code u.Z.code u.t)
def fwf:=u.B.gen_fiberWF u.L.code u.Y.code u.Z.code
def fd:=Prov P u.Γ u.γ (u.B.rel.at_le u.L.code u.Y.code u.Z.code u.t u.fwf)
def fe:=Prov P u.Γ u.γ (u.B.rel.chan.eval u.B.rel.probe.car u.t u.fwf)
lemma fdecode:u.fd ↔ u.shift.a:=⟨(u.H.gen_fiberDecode u.Y u.Z u.typed u.mode u.extensional).1.prove,(u.H.gen_fiberDecode u.Y u.Z u.typed u.mode u.extensional).2.prove⟩
lemma feval:u.a -> u.fd -> u.fe:=fun h => u.H.gen_induction_elim u.Y u.Z u.typed u.mode (u.H.gen_fiberWF_typed u.Y u.Z).1 (u.H.gen_fiberWF_typed u.Y u.Z).2 h (u.H.gen_fiberWF_valid u.Y u.Z)
lemma stable:u.a -> u.shift.a:=GenLaws.shiftInd u.H u.Y u.Z u.typed u.mode (fun _ _ e x => (u.H.rename e).pk_delta_valid (u.Y.rename e) (u.Z.rename e) x.2.1 x.2.2) u.extensional
end Index
def Origin.fQ (w:ShiftModel.World P C):=Prov P w.Γ w.γ (w.B.gen_diagonalQ w.L.code w.Y.code w.Z.code (w.B.gen_fiberWF w.L.code w.Y.code w.Z.code))
end GenModel
end
end OMA.S_wpc_barendregt_geuvers_klop.Labelled
namespace OMA.S_wpc_barendregt_geuvers_klop.Labelled
variable {S:Type} {P:Specification S} {C:ProfileSet S}
local instance:ProbeSem S:=packetSem
namespace WorldCut
lemma close (v:GenModel.Index P C) (h:v.fd):v.shift.fe:=by
  have t:=v.fdecode.mp h
  exact v.shift.feval t (v.shift.fdecode.mpr (v.shift.stable t))
lemma diagonalTruth (w:ShiftModel.World P C):GenModel.Origin.fQ w:=by
  let k:=w.H
  apply GenLaws.buildQ k w.Y w.Z ⟨_,k.gen_fiberWF_typed w.Y w.Z⟩
  intro Δ δ e i
  dsimp only
  intro he ht
  rw [SpecC.gen_fiberWF_ren] at ht ⊢
  let k':=k.rename e
  let w':ShiftModel.World P C:=⟨Δ,δ,w.L.rename e,_,_,_,_,_,_,_,_,_,k',w.Y.rename e,w.Z.rename e⟩
  let v:GenModel.Index P C:=⟨w',i.val,i.2.1,i.2.2,he⟩
  exact (GenLaws.shiftBeta k' (w.Y.rename e) (w.Z.rename e) i he ⟨_,k'.gen_fiberWF_typed (w.Y.rename e) (w.Z.rename e)⟩).1.prove (close v ht)
lemma bottom (w:ShiftModel.World P C):Prov P w.Γ w.γ w.L.bottom:=by
  let u:=GenModel.Origin.diag w
  have a:u.a:=GenLaws.negInd w.H w.Y w.Z
  have h:=u.feval a (u.fdecode.mpr (u.stable a))
  have wf:=w.H.gen_fiberWF_typed w.Y w.Z
  have neg:=(GenLaws.negBeta w.H w.Y w.Z ⟨_,wf⟩).1.prove h
  exact w.L.imp_elim (w.H.gen_diagonalQ_formula w.Y w.Z wf.1 wf.2) w.L.bottom_formula neg (diagonalTruth w)
end WorldCut
end OMA.S_wpc_barendregt_geuvers_klop.Labelled
section
namespace OMA.S_wpc_barendregt_geuvers_klop
universe u
lemma feq {S:Type u} (P:Specification S):
    (fun (i:Set S) => i.Nonempty /\ ∃ Γ t,ValidContext P Γ /\ Normal t /\ i = {s | HasType P Γ t (.sort s)}) = FeasibleProfile P:=by
  funext i
  apply propext
  constructor <;> rintro ⟨hn,Γ,t,hg,ht,he⟩ <;> refine ⟨hn,Γ,t,hg,ht,?_⟩ <;> simpa [Profile,Expr.normalForm_of_normal ht] using he.symm
lemma teq {S:Type u} (P:Specification S):
    (fun (i j k:Set S) => FeasibleProfile P i /\ FeasibleProfile P j /\ FeasibleProfile P k /\ k = {c | ∃ a ∈ i,∃ b ∈ j,P.rule a b c}) = ProfileTriple P:=by
  funext i j k; apply propext
  constructor <;> rintro ⟨a,b,c,d⟩ <;> exact ⟨a,b,c,d⟩
lemma eeq {S:Type u} (P:Specification S):
    (fun (i k:Set S) (p:Bool) => if p then ∃ j,ProfileTriple P i j k else (FeasibleProfile P i /\ FeasibleProfile P k /\ k ⊂ i) ∨ ∃ j,ProfileTriple P j i k) = PrimaryEdge P:=by
  funext i k p; apply propext; cases p
  . constructor
    . rintro (⟨a,b,c⟩ | ⟨j,hj⟩); exact .inclusion a b c; exact .codomain hj
    . intro h; cases h with
      | inclusion a b c => exact Or.inl ⟨a,b,c⟩
      | codomain h => exact Or.inr ⟨_,h⟩
  . constructor
    . rintro ⟨j,hj⟩; exact .domain hj
    . intro h; cases h with | domain h => exact ⟨_,h⟩
lemma peq {V:Type u}:
    (fun (e:V -> V -> Bool -> Prop) (i j:V) (b:Bool) => ∀ R:V -> V -> Bool -> Prop,(∀ x,R x x false) -> (∀ x y z p q,e x y p -> R y z q -> R x z (p.xor q)) -> R i j b) = SignedPath:=by
  funext e i j b; apply propext
  constructor
  . intro h; exact h _ SignedPath.nil (fun _ _ _ _ _ a c => .cons a c)
  . intro h R hn hc; induction h with
    | nil x => exact hn x
    | cons h _ ih => exact hc _ _ _ _ _ h ih
end OMA.S_wpc_barendregt_geuvers_klop
open OMA.S_wpc_barendregt_geuvers_klop
lemma OMA.viaWorld (consume:∀ {n} {P:Specification (Fin n)} {C},(w:Labelled.ShiftModel.World P C) -> Labelled.Prov P w.Γ w.γ w.L.bottom):OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1.H2:=by
  intro n P hw
  intro V F
  rw [show F = FeasibleProfile P from feq P]
  intro _witness T
  rw [show T = ProfileTriple P from teq P]
  intro E
  rw [show E = PrimaryEdge P from eeq P]
  intro Path
  rw [show Path = SignedPath from peq]
  intro Cmp A Pos L G
  have hG:G = SecondaryEdge P:=by
    funext C i k b; apply propext
    cases b
    . constructor
      . rintro ⟨hi,hk,h⟩; exact .positive hi hk h
      . intro h; cases h with | positive hi hk h => exact ⟨hi,hk,h⟩
    . constructor
      . rintro ⟨hi,hk,j,hj,h⟩; exact .negative hi hj hk h
      . intro h; cases h with | negative hi hj hk h => exact ⟨hi,hk,_,hj,h⟩
  rw [hG]
  intro D
  rintro ⟨C,hC,ho,⟨i,hi,j,hj,k,hk,ht⟩,U,hU,hpl,hng,rest⟩
  have hcfg:ForbiddenConfiguration P C:=⟨U,hU,fun I hI => ⟨hpl I hI false,hpl I hI true⟩,hng,rest⟩
  obtain ⟨Δ₀,hv₀,given⟩:=_witness
  have given₀ (I) (hI:FeasibleProfile P I):HasWitness P Δ₀ I:=given I hI
  obtain ⟨Γ₀,hv,⟨W⟩⟩:=Labelled.Witnesses.fromSimultaneous hv₀ given₀
  have hc:Labelled.ProofContext Γ₀ (fun _ => .data):=by intro n A hn hm; cases hm
  obtain ⟨Γ,γ,emb,hΓ,net⟩:=W.terminal_network hC hv hc
  let W':=W.rename emb
  have wrappers (x y:Set (Fin n)) (hx:x ∈ C) (hy:y ∈ C) (p:Bool):∃ R,Labelled.PWrap.Form W' C x y p R:=by
    obtain ⟨a,ha,loop⟩:=ho
    have cc:IsComponent (PrimaryEdge P) C:=hC
    have walk:=cc.all_parities ha loop hx hy p
    let Q (v:Set (Fin n)) (b:Bool):=∃ R,Labelled.PWrap.Form W' C x v b R
    have out:=walk.foldAlong Q (a:=false) (show Q x false from ⟨_,.identity⟩) (by
      intro v z b q hv edge hz acc
      have mv:=cc.between hx hy hv ((Reach.single edge).trans hz)
      have mz:=cc.between hx hy (hv.trans (Reach.single edge)) hz
      obtain ⟨R,hR⟩:=acc
      cases edge with
      | inclusion _ _ sub => simpa only [Bool.xor_false] using (show Q _ q from ⟨_,hR.inclusion sub.1⟩)
      | codomain t => simpa only [Bool.xor_false] using (show Q _ q from ⟨_,hR.positive t⟩)
      | domain t => simpa only [Bool.xor_true] using (show Q _ (!q) from ⟨_,hR.negative t mv mz⟩))
    simpa only [Bool.false_xor] using out
  obtain ⟨f,hf⟩:=wrappers j i hj hi false
  obtain ⟨g,hg⟩:=wrappers k j hk hj false
  have routes (x) (hx:DirectLayer P C x):Nonempty (Labelled.QRoute W' C j x):=by
    obtain ⟨a,ha,b,hb,t⟩:=hx.2
    obtain ⟨v,hv⟩:=wrappers j a hj ha false
    obtain ⟨u,hu⟩:=wrappers b j hb hj false
    exact ⟨⟨a,b,t,v,hv,u,hu⟩⟩
  let L:Labelled.Setup P Γ γ C:=⟨W',net,j,i,k,ht,hi,hj,hk,f,hf,g,hg,fun x hx => (routes x hx).some⟩
  obtain ⟨B,_,_,_,_,_,_,j,h,hB,hj,hh⟩:=Labelled.SpecC.exists_formed (L:=L) hC ho hcfg
  let Y:=L.quantifiers j hj
  let Z:=L.quantifiers h hh
  let w:Labelled.ShiftModel.World P C:=⟨Γ,γ,L,_,_,_,_,_,_,_,_,B,hB,Y,Z⟩
  obtain ⟨b,hb,mb⟩:=consume w
  exact (Labelled.no_proof_at_target hw hΓ ⟨.terminal (L.wits.allData L.base L.triple.codomain),L.wits.normal L.base L.triple.codomain⟩ hb mb).elim
end
theorem wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_case2Proof : OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1.H2 := OMA.viaWorld OMA.S_wpc_barendregt_geuvers_klop.Labelled.WorldCut.bottom
theorem OMA.solution : OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1.H2 :=
  OMA.R_wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_R1.main wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_case1Proof wpc_barendregt_geuvers_klop_R1_H2_R1_H3_R1_H2_case2Proof
