import OMAStatements.S_mo_460380
import Mathlib

namespace OMA.Mo460380
open OMA.S_mo_460380

private theorem simplex_ext {m n} {f g : SimplexHom m n}
    (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f
  cases g
  congr
  funext i
  exact Fin.ext (h i)

private theorem s_ext {X Y} {f g : SSetHom X Y} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem b_ext {X Y} {f g : BSSetHom X Y} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem t_ext {X Y} {f g : TSSetHom X Y} (h : f.app = g.app) : f = g := by
  cases f
  cases g
  cases h
  rfl

private theorem oplus_id (k l : Nat) :
    (SimplexHom.id k).oplus (SimplexHom.id l) = SimplexHom.id (k+l+1) := by
  apply simplex_ext
  intro i
  simp only [SimplexHom.oplus, SimplexHom.id]
  split
  · rfl
  · change k+1+(i.val-(k+1)) = i.val
    omega

private def adjB (X : S_mo_460380.SSet) (Y : BSSet) :
    SSetHom X (codiagonal Y) ≃ BSSetHom (oplusStar X) Y where
  toFun F :=
    { app := fun k l x => (F.app _ x).app k l (SimplexHom.id _)
      naturality := fun f g x => by
        dsimp only [oplusStar] at x
        rw [show (oplusStar X).map f g x = X.map (f.oplus g) x from rfl, F.naturality]
        exact (F.app _ x).naturality f g (SimplexHom.id _) }
  invFun G :=
    { app := fun _ x =>
        { app := fun k l a => G.app k l (X.map a x)
          naturality := fun f g a => by
            dsimp only [oplusStar, oplus3Star, standardSimplex] at a
            change G.app _ _ (X.map (a.comp (f.oplus g)) x) = _
            rw [X.map_comp]
            exact G.naturality f g _ }
      naturality := fun f x => by
        apply b_ext
        funext k l a
        exact congrArg (G.app k l) (X.map_comp f a x).symm }
  left_inv F := by
    apply s_ext
    funext n x
    apply b_ext
    funext k l a
    exact congrArg (fun q => q.app k l (SimplexHom.id _)) (F.naturality a x)
  right_inv G := by
    apply b_ext
    funext k l x
    exact congrArg (G.app k l) (X.map_id _ x)

private def adjT (X : S_mo_460380.SSet) (Z : TSSet) :
    SSetHom X (cotrigonal Z) ≃ TSSetHom (oplus3Star X) Z where
  toFun F :=
    { app := fun k l m x => (F.app _ x).app k l m (SimplexHom.id _)
      naturality := fun f g h x => by
        dsimp only [oplus3Star] at x
        rw [show (oplus3Star X).map f g h x = X.map ((f.oplus g).oplus h) x from rfl,
          F.naturality]
        exact (F.app _ x).naturality f g h (SimplexHom.id _) }
  invFun G :=
    { app := fun _ x =>
        { app := fun k l m a => G.app k l m (X.map a x)
          naturality := fun f g h a => by
            dsimp only [oplusStar, oplus3Star, standardSimplex] at a
            change G.app _ _ _ (X.map (a.comp ((f.oplus g).oplus h)) x) = _
            rw [X.map_comp]
            exact G.naturality f g h _ }
      naturality := fun f x => by
        apply t_ext
        funext k l m a
        exact congrArg (G.app k l m) (X.map_comp f a x).symm }
  left_inv F := by
    apply s_ext
    funext n x
    apply t_ext
    funext k l m a
    exact congrArg (fun q => q.app k l m (SimplexHom.id _)) (F.naturality a x)
  right_inv G := by
    apply t_ext
    funext k l m x
    exact congrArg (G.app k l m) (X.map_id _ x)

private def adjL (Y : BSSet) (Z : TSSet) :
    BSSetHom Y (sCodiagonal Z) ≃ TSSetHom (sOplusStar Y) Z where
  toFun F :=
    { app := fun k l m x => (F.app k _ x).app l m (SimplexHom.id _)
      naturality := fun f g h x => by
        dsimp only [sOplusStar] at x
        rw [show (sOplusStar Y).map f g h x = Y.map f (g.oplus h) x from rfl,
          F.naturality]
        change Z.map f _ _ ((F.app _ _ x).app _ _ (g.oplus h)) = _
        refine Eq.trans (congrArg (Z.map f (SimplexHom.id _) (SimplexHom.id _))
          ((F.app _ _ x).naturality g h (SimplexHom.id _))) ?_
        exact (Z.map_comp (SimplexHom.id _) f g (SimplexHom.id _) h (SimplexHom.id _) _).symm }
  invFun G :=
    { app := fun k _ x =>
        { app := fun l m a => G.app k l m (Y.map (SimplexHom.id k) a x)
          naturality := fun g h a => by
            dsimp only [oplusStar, oplus3Star, standardSimplex] at a
            change G.app _ _ _ (Y.map (SimplexHom.id _) (a.comp (g.oplus h)) x) = _
            rw [show Y.map (SimplexHom.id _) (a.comp (g.oplus h)) x =
              Y.map (SimplexHom.id _) (g.oplus h) (Y.map (SimplexHom.id _) a x) from
                Y.map_comp (SimplexHom.id _) (SimplexHom.id _) a (g.oplus h) x]
            exact G.naturality (SimplexHom.id _) g h _ }
      naturality := fun f b x => by
        apply b_ext
        funext l m a
        dsimp only [codiagonal, oplusStar, standardSimplex] at a
        change G.app _ l m (Y.map (SimplexHom.id _) a (Y.map f b x)) =
          Z.map f (SimplexHom.id l) (SimplexHom.id m) (G.app _ l m
            (Y.map (SimplexHom.id _) (b.comp a) x))
        rw [← Y.map_comp]
        have H := G.naturality f (SimplexHom.id l) (SimplexHom.id m)
          (Y.map (SimplexHom.id _) (b.comp a) x)
        refine Eq.trans ?_ H
        change G.app _ l m (Y.map f (b.comp a) x) =
          G.app _ l m (Y.map f ((SimplexHom.id l).oplus (SimplexHom.id m))
            (Y.map (SimplexHom.id _) (b.comp a) x))
        rw [← Y.map_comp, oplus_id]
        rfl }
  left_inv F := by
    apply b_ext
    funext k n x
    apply b_ext
    funext l m a
    have H := congrArg (fun q => q.app l m (SimplexHom.id _))
      (F.naturality (SimplexHom.id k) a x)
    exact H.trans (Z.map_id _ _ _ _)
  right_inv G := by
    apply t_ext
    funext k l m x
    exact congrArg (G.app k l m) (Y.map_id _ _ x)

private def adjR (Y : BSSet) (Z : TSSet) :
    BSSetHom Y (codiagonalS Z) ≃ TSSetHom (oplusSStar Y) Z where
  toFun F :=
    { app := fun k l m x => (F.app _ m x).app k l (SimplexHom.id _)
      naturality := fun f g h x => by
        dsimp only [oplusSStar] at x
        rw [show (oplusSStar Y).map f g h x = Y.map (f.oplus g) h x from rfl,
          F.naturality]
        change Z.map _ _ h ((F.app _ _ x).app _ _ (f.oplus g)) = _
        refine Eq.trans (congrArg (Z.map (SimplexHom.id _) (SimplexHom.id _) h)
          ((F.app _ _ x).naturality f g (SimplexHom.id _))) ?_
        exact (Z.map_comp f (SimplexHom.id _) g (SimplexHom.id _) (SimplexHom.id _) h _).symm }
  invFun G :=
    { app := fun _ m x =>
        { app := fun k l a => G.app k l m (Y.map a (SimplexHom.id m) x)
          naturality := fun f g a => by
            dsimp only [oplusStar, standardSimplex] at a
            change G.app _ _ _ (Y.map (a.comp (f.oplus g)) (SimplexHom.id _) x) = _
            rw [show Y.map (a.comp (f.oplus g)) (SimplexHom.id _) x =
              Y.map (f.oplus g) (SimplexHom.id _) (Y.map a (SimplexHom.id _) x) from
                Y.map_comp a (f.oplus g) (SimplexHom.id _) (SimplexHom.id _) x]
            exact G.naturality f g (SimplexHom.id _) _ }
      naturality := fun b h x => by
        apply b_ext
        funext k l a
        dsimp only [codiagonal, oplusStar, standardSimplex] at a
        change G.app k l _ (Y.map a (SimplexHom.id _) (Y.map b h x)) =
          Z.map (SimplexHom.id k) (SimplexHom.id l) h (G.app k l _
            (Y.map (b.comp a) (SimplexHom.id _) x))
        rw [← Y.map_comp]
        refine Eq.trans ?_ (G.naturality (SimplexHom.id k) (SimplexHom.id l) h
          (Y.map (b.comp a) (SimplexHom.id _) x))
        change G.app k l _ (Y.map (b.comp a) h x) =
          G.app k l _ (Y.map ((SimplexHom.id k).oplus (SimplexHom.id l)) h
            (Y.map (b.comp a) (SimplexHom.id _) x))
        rw [← Y.map_comp, oplus_id]
        rfl }
  left_inv F := by
    apply b_ext
    funext n m x
    apply b_ext
    funext k l a
    have H := congrArg (fun q => q.app k l (SimplexHom.id _))
      (F.naturality a (SimplexHom.id m) x)
    exact H.trans (Z.map_id _ _ _ _)
  right_inv G := by
    apply t_ext
    funext k l m x
    exact congrArg (G.app k l m) (Y.map_id _ _ x)

private theorem regroup (k l m : Nat) : k + (l+m+1) + 1 = k+l+1+m+1 := by omega

private def reindex {n m : Nat} (e : n = m) : SimplexHom n m where
  toFun i := ⟨i.val, e ▸ i.isLt⟩
  monotone' _ _ h := h

private theorem oplus_assoc_val {k k' l l' m m'}
    (f : SimplexHom k k') (g : SimplexHom l l') (h : SimplexHom m m')
    (i : Fin ((k+l+1+m+1)+1)) (j : Fin ((k+(l+m+1)+1)+1))
    (e : i.val = j.val) :
    (((f.oplus g).oplus h).toFun i).val = ((f.oplus (g.oplus h)).toFun j).val := by
  by_cases hk : i.val < k+1
  · have hi : i.val < k+l+1+1 := by omega
    have hj : j.val < k+1 := by omega
    simp only [SimplexHom.oplus, dif_pos hi, dif_pos hk, dif_pos hj, Fin.val_mk]
    exact congrArg (fun z => (f.toFun z).val) (Fin.ext e)
  · have hj : ¬ j.val < k+1 := by omega
    by_cases hl : i.val < k+l+1+1
    · have hlj : j.val-(k+1) < l+1 := by omega
      simp only [SimplexHom.oplus, dif_pos hl, dif_neg hk, dif_neg hj, dif_pos hlj, Fin.val_mk]
      exact congrArg (fun z => k'+1+(g.toFun z).val)
        (Fin.ext (show i.val-(k+1) = j.val-(k+1) by omega))
    · have hlj : ¬ j.val-(k+1) < l+1 := by omega
      simp only [SimplexHom.oplus, dif_neg hl, dif_neg hj, dif_neg hlj, Fin.val_mk]
      have he : (⟨i.val-(k+l+1+1), by omega⟩ : Fin (m+1)) =
          ⟨j.val-(k+1)-(l+1), by omega⟩ :=
        Fin.ext (show i.val-(k+l+1+1) = j.val-(k+1)-(l+1) by omega)
      have hh := congrArg (fun z => (h.toFun z).val) he
      omega

private def regroupHom (X : S_mo_460380.SSet) :
    TSSetHom (sOplusStar (oplusStar X)) (oplus3Star X) where
  app k l m := X.map (reindex (regroup k l m).symm)
  naturality {k k' l l' m m'} f g h x := by
    dsimp only [sOplusStar, oplusStar, oplus3Star] at x ⊢
    rw [← X.map_comp, ← X.map_comp]
    congr 1
    apply simplex_ext
    intro i
    exact (oplus_assoc_val f g h i ((reindex (regroup k l m).symm).toFun i) rfl).symm

private def ungroupHom (X : S_mo_460380.SSet) :
    TSSetHom (oplus3Star X) (sOplusStar (oplusStar X)) where
  app k l m := X.map (reindex (regroup k l m))
  naturality {k k' l l' m m'} f g h x := by
    dsimp only [sOplusStar, oplusStar, oplus3Star] at x ⊢
    rw [← X.map_comp, ← X.map_comp]
    congr 1
    apply simplex_ext
    intro i
    exact oplus_assoc_val f g h ((reindex (regroup k l m)).toFun i) i rfl

private def regroupEquiv (X : S_mo_460380.SSet) (Z : TSSet) :
    TSSetHom (oplus3Star X) Z ≃ TSSetHom (sOplusStar (oplusStar X)) Z where
  toFun F :=
    { app := fun k l m x => F.app k l m ((regroupHom X).app k l m x)
      naturality := fun f g h x => by
        rw [(regroupHom X).naturality, F.naturality] }
  invFun F :=
    { app := fun k l m x => F.app k l m ((ungroupHom X).app k l m x)
      naturality := fun f g h x => by
        rw [(ungroupHom X).naturality, F.naturality] }
  left_inv F := by
    apply t_ext
    funext k l m x
    dsimp only [oplus3Star, sOplusStar, oplusStar] at x
    exact congrArg (F.app k l m) ((X.map_comp _ _ x).symm.trans (X.map_id _ x))
  right_inv F := by
    apply t_ext
    funext k l m x
    dsimp only [oplus3Star, sOplusStar, oplusStar] at x
    exact congrArg (F.app k l m) ((X.map_comp _ _ x).symm.trans (X.map_id _ x))

private def leftEquiv (Z : TSSet) (n : Nat) :
    (cotrigonal Z).obj n ≃ (codiagonal (sCodiagonal Z)).obj n :=
  (regroupEquiv (standardSimplex n) Z).trans (adjL (oplusStar (standardSimplex n)) Z).symm

private def rightEquiv (Z : TSSet) (n : Nat) :
    (cotrigonal Z).obj n ≃ (codiagonal (codiagonalS Z)).obj n :=
  (adjR (oplusStar (standardSimplex n)) Z).symm

private def isoOfEquiv (X Y : S_mo_460380.SSet) (e : ∀ n, X.obj n ≃ Y.obj n)
    (H : ∀ {m n} (f : SimplexHom m n) x, e m (X.map f x) = Y.map f (e n x)) :
    SSetIso X Y where
  toHom := ⟨fun n => e n, H⟩
  invHom :=
    { app := fun n => (e n).symm
      naturality := fun {m n} f y => by
        apply (e m).injective
        rw [Equiv.apply_symm_apply, H, Equiv.apply_symm_apply] }
  left_inv := fun n => (e n).symm_apply_apply
  right_inv := fun n => (e n).apply_symm_apply

private def leftIso (Z : TSSet) : SSetIso (codiagonal (sCodiagonal Z)) (cotrigonal Z) :=
  let I := isoOfEquiv _ _ (leftEquiv Z) (fun _ _ => rfl)
  ⟨I.invHom, I.toHom, I.right_inv, I.left_inv⟩

private def rightIso (Z : TSSet) : SSetIso (cotrigonal Z) (codiagonal (codiagonalS Z)) :=
  isoOfEquiv _ _ (rightEquiv Z) (fun _ _ => rfl)

private def HasCut {n} (a : SimplexHom n 1) : Prop :=
  ∃ i j, a.toFun i ≠ a.toFun j

private abbrev Edge (n : Nat) := Fin 2 × {a : SimplexHom n 1 // HasCut a}

private noncomputable def mark {n} (c : Option (Fin 2)) (a : SimplexHom n 1) :
    Option (Edge n) := by
  classical
  exact if h : HasCut a then c.map (fun d => (d, ⟨a, h⟩)) else none

private theorem mark_of_constant {n} {a : SimplexHom n 1} (h : ¬ HasCut a)
    (c : Option (Fin 2)) : mark c a = none := by
  classical
  simp [mark, h]

private noncomputable def pull {m n} (f : SimplexHom m n) : Option (Edge n) → Option (Edge m)
  | none => none
  | some (c, a) => mark (some c) (a.val.comp f)

private theorem pull_mark {m n} (f : SimplexHom m n) (c : Option (Fin 2))
    (a : SimplexHom n 1) : pull f (mark c a) = mark c (a.comp f) := by
  classical
  by_cases h : HasCut a
  · cases c <;> simp [mark, h, pull]
  · have hc : ¬ HasCut (a.comp f) := by
      rintro ⟨i, j, hij⟩
      exact h ⟨f.toFun i, f.toFun j, hij⟩
    simp [mark, h, hc, pull]

private theorem pull_id {n} (x : Option (Edge n)) : pull (SimplexHom.id n) x = x := by
  classical
  cases x with
  | none => rfl
  | some x =>
    obtain ⟨c, a, ha⟩ := x
    change mark (some c) a = _
    simp [mark, ha]

private theorem pull_comp {k m n} (f : SimplexHom m n) (g : SimplexHom k m)
    (x : Option (Edge n)) : pull (f.comp g) x = pull g (pull f x) := by
  cases x with
  | none => rfl
  | some x =>
    obtain ⟨c, a, ha⟩ := x
    exact (pull_mark g (some c) (a.comp f)).symm

private abbrev WObj (k l : Nat) :=
  {p : Option (Edge k) × Option (Edge l) // p.1 = none ∨ p.2 = none}

private noncomputable def wedge : BSSet where
  obj := WObj
  map f g p := ⟨(pull f p.val.1, pull g p.val.2), by
    rcases p.property with h | h
    · exact Or.inl (congrArg (pull f) h)
    · exact Or.inr (congrArg (pull g) h)⟩
  map_id _ _ p := Subtype.ext (Prod.ext (pull_id p.val.1) (pull_id p.val.2))
  map_comp f' f g' g p :=
    Subtype.ext (Prod.ext (pull_comp f' f p.val.1) (pull_comp g' g p.val.2))

private def inLeft (k l : Nat) : SimplexHom k (k+l+1) where
  toFun i := ⟨i.val, by have := i.isLt; omega⟩
  monotone' _ _ h := h

private def inRight (k l : Nat) : SimplexHom l (k+l+1) where
  toFun i := ⟨k+1+i.val, by have := i.isLt; omega⟩
  monotone' _ _ h := Nat.add_le_add_left h _

private theorem inLeft_naturality {k k' l l'} (f : SimplexHom k k') (g : SimplexHom l l') :
    (inLeft k' l').comp f = (f.oplus g).comp (inLeft k l) := by
  apply simplex_ext
  intro i
  simp only [SimplexHom.comp, inLeft, SimplexHom.oplus, Fin.val_mk, dif_pos i.isLt]

private theorem inRight_naturality {k k' l l'} (f : SimplexHom k k') (g : SimplexHom l l') :
    (inRight k' l').comp g = (f.oplus g).comp (inRight k l) := by
  apply simplex_ext
  intro i
  simp only [SimplexHom.comp, inRight, SimplexHom.oplus, Fin.val_mk,
    dif_neg (Nat.not_lt_of_ge (Nat.le_add_right (k+1) i.val)), Nat.add_sub_cancel_left]

private theorem oneCut {k l} (a : SimplexHom (k+l+1) 1) :
    ¬ HasCut (a.comp (inLeft k l)) ∨ ¬ HasCut (a.comp (inRight k l)) := by
  by_contra! h
  obtain ⟨⟨i, j, hij⟩, ⟨r, s, hrs⟩⟩ := h
  have H (u : Fin (k+1)) (v : Fin (l+1)) :
      ((a.comp (inLeft k l)).toFun u).val ≤ ((a.comp (inRight k l)).toFun v).val := by
    apply a.monotone'
    change u.val ≤ k+1+v.val
    have := u.isLt
    omega
  have h₁ := H i r
  have h₂ := H i s
  have h₃ := H j r
  have h₄ := H j s
  have hi := ((a.comp (inLeft k l)).toFun i).isLt
  have hj := ((a.comp (inLeft k l)).toFun j).isLt
  have hr := ((a.comp (inRight k l)).toFun r).isLt
  have hs := ((a.comp (inRight k l)).toFun s).isLt
  have hij' := mt Fin.ext hij
  have hrs' := mt Fin.ext hrs
  omega

private noncomputable def wedgeSimplex (c d : Option (Fin 2)) : (codiagonal wedge).obj 1 where
  app k l a := ⟨(mark c (a.comp (inLeft k l)), mark d (a.comp (inRight k l))), by
    rcases oneCut a with h | h
    · exact Or.inl (mark_of_constant h c)
    · exact Or.inr (mark_of_constant h d)⟩
  naturality {k k' l l'} f g a := by
    apply Subtype.ext
    apply Prod.ext
    · change mark c ((a.comp (f.oplus g)).comp (inLeft k l)) =
        pull f (mark c (a.comp (inLeft k' l')))
      rw [pull_mark]
      exact congrArg (fun z => mark c (a.comp z)) (inLeft_naturality f g).symm
    · change mark d ((a.comp (f.oplus g)).comp (inRight k l)) =
        pull g (mark d (a.comp (inRight k' l')))
      rw [pull_mark]
      exact congrArg (fun z => mark d (a.comp z)) (inRight_naturality f g).symm

private theorem idHasCut : HasCut (SimplexHom.id 1) := by
  exact ⟨0, 1, by decide⟩

private theorem cutOne {a : SimplexHom 1 1} (h : HasCut a) : a = SimplexHom.id 1 := by
  obtain ⟨i, j, hij⟩ := h
  have hne : a.toFun 0 ≠ a.toFun 1 := by
    intro he
    apply hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact he | exact he.symm
  have hle : (a.toFun 0).val ≤ (a.toFun 1).val := a.monotone' 0 1 (by decide)
  have hne' := mt Fin.ext hne
  have h0 := (a.toFun 0).isLt
  have h1 := (a.toFun 1).isLt
  apply simplex_ext
  intro i
  fin_cases i
  · change (a.toFun 0).val = 0
    omega
  · change (a.toFun 1).val = 1
    omega

private def edgeOne : Edge 1 ≃ Fin 2 where
  toFun := Prod.fst
  invFun c := (c, ⟨SimplexHom.id 1, idHasCut⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (cutOne x.2.property).symm)
  right_inv _ := rfl

private def exclusiveEquiv (A B : Type) :
    {p : Option A × Option B // p.1 = none ∨ p.2 = none} ≃ Option (A ⊕ B) where
  toFun p := match p.val with
    | (none, y) => y.map Sum.inr
    | (some x, _) => some (Sum.inl x)
  invFun
    | none => ⟨(none, none), Or.inl rfl⟩
    | some (.inl x) => ⟨(some x, none), Or.inr rfl⟩
    | some (.inr y) => ⟨(none, some y), Or.inl rfl⟩
  left_inv := by
    rintro ⟨⟨_ | x, _ | y⟩, h⟩
    · rfl
    · rfl
    · rfl
    · rcases h with h | h <;> cases h
  right_inv := by
    rintro (_ | _ | _) <;> rfl

private def wedgeDiag : (naiveDiag wedge).obj 1 ≃ Fin 5 :=
  (exclusiveEquiv _ _).trans ((Equiv.optionCongr
    ((Equiv.sumCongr edgeOne edgeOne).trans finSumFinEquiv)).trans (finSuccEquiv 4).symm)

private def leftTest : SimplexHom (1+0+1) 1 where
  toFun i := ⟨min i.val 1, by omega⟩
  monotone' _ _ h := min_le_min_right 1 h

private def rightTest : SimplexHom (0+1+1) 1 where
  toFun i := ⟨i.val-1, by have := i.isLt; omega⟩
  monotone' _ _ h := Nat.sub_le_sub_right h 1

private theorem eval_left (c d : Option (Fin 2)) :
    ((wedgeSimplex c d).app 1 0 leftTest).val.1.map Prod.fst = c := by
  classical
  have H : leftTest.comp (inLeft 1 0) = SimplexHom.id 1 := by
    apply simplex_ext
    intro i
    change min i.val 1 = i.val
    have := i.isLt
    omega
  change (mark c (leftTest.comp (inLeft 1 0))).map Prod.fst = c
  rw [H]
  cases c <;> simp [mark, idHasCut]

private theorem eval_right (c d : Option (Fin 2)) :
    ((wedgeSimplex c d).app 0 1 rightTest).val.2.map Prod.fst = d := by
  classical
  have H : rightTest.comp (inRight 0 1) = SimplexHom.id 1 := by
    apply simplex_ext
    intro i
    change 0+1+i.val-1 = i.val
    omega
  change (mark d (rightTest.comp (inRight 0 1))).map Prod.fst = d
  rw [H]
  cases d <;> simp [mark, idHasCut]

private def sixPairs : Fin 6 ≃ Fin 2 × Option (Fin 2) :=
  (finProdFinEquiv (m := 2) (n := 3)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (finSuccEquiv 2))

private theorem wedgeSix :
    ∃ f : Fin 6 → (codiagonal wedge).obj 1, Function.Injective f := by
  refine ⟨fun i => wedgeSimplex (some (sixPairs i).1) (sixPairs i).2, ?_⟩
  intro i j h
  apply sixPairs.injective
  apply Prod.ext
  · apply Option.some.inj
    simpa only [eval_left] using congrArg (fun q => (q.app 1 0 leftTest).val.1.map Prod.fst) h
  · simpa only [eval_right] using congrArg (fun q => (q.app 0 1 rightTest).val.2.map Prod.fst) h

end OMA.Mo460380

open OMA.Mo460380 in
theorem OMA.solution : type_of% @OMA.S_mo_460380.main :=
  ⟨fun X Y => ⟨adjB X Y⟩,
   fun Y Z => ⟨adjL Y Z⟩,
   fun Y Z => ⟨adjR Y Z⟩,
   fun X Z => ⟨adjT X Z⟩,
   fun Z => ⟨⟨leftIso Z⟩, ⟨rightIso Z⟩⟩,
   ⟨wedge, ⟨wedgeDiag⟩, wedgeSix⟩⟩
