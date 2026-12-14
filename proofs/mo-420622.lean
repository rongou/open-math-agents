import OMAStatements.S_mo_420622
import Mathlib
open OMA.S_mo_420622
namespace Counter420622
abbrev Z2 := ℤ × ℤ
def s := AddMonoidHom.id ℤ
def t : Z2 →+ Z2 where
  toFun z := (z.2,z.1)
  map_zero' := rfl
  map_add' _ _ := rfl
def u : ℤ →+ ℤ := -s
def i : ℤ →+ Z2 := s.prod s
def q : Z2 →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
def free (X : Space) : Space where
  carrier := X.carrier × Bool
  flip z := (X.flip z.1,!z.2)
  inv z := by rcases z with ⟨x,b⟩; simp [X.inv x]
def proj (X : Space) : Cover (free X) X where
  p := Prod.fst
  eqv _ := rfl
  onto x := ⟨(x,false),rfl⟩
theorem exactSeq : SheafExact s t u i q := by
  refine ⟨fun a b h => congrArg Prod.fst h, fun _ => rfl, ?_, ?_, ?_⟩
  · intro b
    change b.2 - b.1 = -(b.1 - b.2)
    omega
  · intro X g
    constructor
    · intro h
      have eq x : (g.val x).1 = (g.val x).2 := sub_eq_zero.mp (h x)
      exact ⟨⟨fun x => (g.val x).1, fun x => (congrArg Prod.fst (g.property x)).trans (eq x).symm⟩, fun x => Prod.ext rfl (eq x)⟩
    · rintro ⟨f,h⟩ x; rw [← h x]; change f.val x - f.val x = 0; omega
  · intro X g
    let f := fun z : (free X).carrier => if z.2 then (0,-g.val z.1) else (g.val z.1,0)
    refine ⟨free X,proj X,⟨f,?_⟩,?_⟩
    · rintro ⟨x,b⟩; have hx : g.val (X.flip x) = -g.val x := g.property x; cases b <;> simp [free,f,t,hx]
    · rintro ⟨x,b⟩; cases b <;> simp [f,q,proj]

theorem primitive {M : Type} [AddCommGroup M] {X Y : Space} (P : Cover Y X)
    (c : ∀ a b, P.p a = P.p b → M)
    (hc : ∀ a b d h k, c a b h + c b d k = c a d (h.trans k)) :
    ∃ g : Y.carrier → M, ∀ a b h, g b = g a + c a b h := by
  classical
  choose v hv using P.onto
  refine ⟨fun a => c (v (P.p a)) a (hv _), ?_⟩
  intro a b h
  have H := hc (v (P.p a)) a b (hv _) h
  rw [H]
  have aux (x y : Y.carrier) (e : x = y) (hx : P.p x = P.p b) (hy : P.p y = P.p b) : c x b hx = c y b hy := by
    subst y
    rfl
  exact aux _ _ (congrArg v h.symm) _ _

theorem flS : Flasque ℤ s := by
  intro X Y P c he hc
  obtain ⟨g,hg⟩ := primitive P c hc
  refine ⟨⟨fun a => (g a + g (Y.flip a)) / 2, fun a => ?_⟩,?_⟩
  · change (g (Y.flip a) + g (Y.flip (Y.flip a))) / 2 = (g a + g (Y.flip a)) / 2
    rw [Y.inv a,add_comm]
  · intro a b h
    have k : P.p (Y.flip a) = P.p (Y.flip b) := by rw [P.eqv,P.eqv,h]
    have h1 := hg a b h; have h2 := hg _ _ k; rw [he] at h2
    change g (Y.flip b) = g (Y.flip a) + c a b h at h2; dsimp only; omega
theorem flT : Flasque Z2 t := by
  intro X Y P c he hc
  obtain ⟨g,hg⟩ := primitive P c hc
  refine ⟨⟨fun a => ((g a).1,(g (Y.flip a)).1), fun a => ?_⟩,?_⟩
  · simp [t,Y.inv a]
  · intro a b h
    have k : P.p (Y.flip a) = P.p (Y.flip b) := by rw [P.eqv,P.eqv,h]
    have h1 := congrArg Prod.fst (hg a b h)
    have h2 := congrArg Prod.fst (hg _ _ k)
    have he' := he a b h
    have h2' : (g (Y.flip b)).1 = (g (Y.flip a)).1 + (t (c a b h)).1 := by rw [h2,he']; rfl
    apply Prod.ext
    · dsimp at h1 ⊢; omega
    · dsimp [t] at h2' ⊢; omega
def pt : Space := ⟨Unit,id,fun _ => rfl⟩
def two : Space := ⟨Bool,Bool.not,Bool.not_not⟩
def cov : Cover two pt := ⟨fun _ => (), fun _ => rfl,fun _ => ⟨false,rfl⟩⟩
def v (b : Bool) : ℤ := if b then 1 else 0
theorem notFl : ¬ Flasque ℤ u := by
  intro hf; obtain ⟨f,h⟩ := hf pt two cov (fun a b _ => v b-v a) (by intro a b _; cases a <;> cases b <;> decide) (by intros; omega)
  have H := h false true rfl; have E := f.property false
  change (1:ℤ)-0 = f.val true - f.val false at H; change f.val true = -f.val false at E; omega
end Counter420622
open Counter420622
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420622.main) := by
  intro H
  exact notFl (H _ _ _ s t u i q (fun _ => rfl) (fun _ => rfl) (fun z => neg_neg z) exactSeq flS flT)
