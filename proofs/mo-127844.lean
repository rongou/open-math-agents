import OMAStatements.S_mo_127844
import Mathlib
-- Credit: @pankajarm

namespace OMA.X195w1_127844

open OMA.S_mo_127844

lemma bij_ext {α β : Type} (f g : Bijection α β) (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  obtain ⟨tf, inf, lf, rf⟩ := f
  obtain ⟨tg, ing, lg, rg⟩ := g
  have ht : tf = tg := funext h
  subst ht
  have hi : inf = ing := by
    funext y
    have := lf (ing y)
    rw [rg] at this
    exact this
  subst hi
  rfl

lemma gb_ext (G : Groupoid) (b c : GroupoidBisection G) (h : ∀ m, b.sectionMap m = c.sectionMap m) :
    b = c := by
  obtain ⟨sb, hsb, tb, htb⟩ := b
  obtain ⟨sc, hsc, tc, htc⟩ := c
  have hs : sb = sc := funext h
  subst hs
  have : tb = tc := bij_ext _ _ (fun m => by rw [← htb, ← htc])
  subst this
  rfl

lemma comp_congr (G : Groupoid) {g g' f f' : G.Arr} (hg : g = g') (hf : f = f')
    (h : G.src g = G.tgt f) (h' : G.src g' = G.tgt f') : G.comp g f h = G.comp g' f' h' := by
  subst hg; subst hf; rfl

def GGs (G : Groupoid) : GroupStruct (GroupoidBisection G) where
  mul := groupoidBisMul G
  one := groupoidBisOne G
  inv := groupoidBisInv G
  mul_assoc a b c := by
    apply gb_ext; intro m
    exact G.comp_assoc _ _ _ _ _
  one_mul a := by
    apply gb_ext; intro m
    show G.comp (G.unit (a.tgtBijection.toFun m)) (a.sectionMap m) _ = a.sectionMap m
    exact (comp_congr G (congrArg G.unit (a.tgt_eq m).symm) rfl _ _).trans (G.comp_unit_left _)
  mul_one a := by
    apply gb_ext; intro m
    show G.comp (a.sectionMap m) (G.unit m) _ = a.sectionMap m
    exact (comp_congr G rfl (congrArg G.unit (a.src_eq m).symm) _ _).trans (G.comp_unit_right _)
  mul_left_inv a := by
    apply gb_ext; intro m
    show G.comp (G.inv (a.sectionMap (a.tgtBijection.invFun (a.tgtBijection.toFun m))))
      (a.sectionMap m) _ = G.unit m
    refine (comp_congr G (congrArg (fun z => G.inv (a.sectionMap z)) (a.tgtBijection.left_inv m)) rfl _
      (G.src_inv _)).trans ?_
    rw [G.comp_inv_left, a.src_eq]
  mul_right_inv a := by
    apply gb_ext; intro m
    show G.comp (a.sectionMap (a.tgtBijection.invFun m))
      (G.inv (a.sectionMap (a.tgtBijection.invFun m))) _ = G.unit m
    rw [G.comp_inv_right, a.tgt_eq, a.tgtBijection.right_inv]

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Simp
variable (S : SimplicialSet)

def TF (γ : S.obj 2) (t : S.obj 1 × S.obj 1 × S.obj 1) : Prop :=
  S.face 1 ⟨0, by omega⟩ γ = t.1 ∧ S.face 1 ⟨1, by omega⟩ γ = t.2.1 ∧ S.face 1 ⟨2, by omega⟩ γ = t.2.2

def Tri (g h f : S.obj 1) : Prop := ∃ γ, TF S γ (g, h, f)

def src1 (f : S.obj 1) : S.obj 0 := S.face 0 ⟨1, by omega⟩ f
def tgt1 (f : S.obj 1) : S.obj 0 := S.face 0 ⟨0, by omega⟩ f
def s0v (x : S.obj 0) : S.obj 1 := S.degen 0 ⟨0, by omega⟩ x

lemma ff00 (γ : S.obj 2) : S.face 0 ⟨0, by omega⟩ (S.face 1 ⟨1, by omega⟩ γ) =
    S.face 0 ⟨0, by omega⟩ (S.face 1 ⟨0, by omega⟩ γ) :=
  S.face_face 0 ⟨0, by omega⟩ ⟨0, by omega⟩ (le_refl _) γ
lemma ff01 (γ : S.obj 2) : S.face 0 ⟨0, by omega⟩ (S.face 1 ⟨2, by omega⟩ γ) =
    S.face 0 ⟨1, by omega⟩ (S.face 1 ⟨0, by omega⟩ γ) :=
  S.face_face 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) γ
lemma ff11 (γ : S.obj 2) : S.face 0 ⟨1, by omega⟩ (S.face 1 ⟨2, by omega⟩ γ) =
    S.face 0 ⟨1, by omega⟩ (S.face 1 ⟨1, by omega⟩ γ) :=
  S.face_face 0 ⟨1, by omega⟩ ⟨1, by omega⟩ (le_refl _) γ

lemma FF (i j : ℕ) (hij : i ≤ j) (hj : j < 3) (ω : S.obj 3) :
    S.face 1 ⟨i, by omega⟩ (S.face 2 ⟨j + 1, by omega⟩ ω) =
    S.face 1 ⟨j, by omega⟩ (S.face 2 ⟨i, by omega⟩ ω) :=
  S.face_face 1 ⟨i, by omega⟩ ⟨j, by omega⟩ hij ω

lemma tri_vert {g h f : S.obj 1} (t : Tri S g h f) :
    src1 S h = src1 S f ∧ tgt1 S h = tgt1 S g ∧ tgt1 S f = src1 S g := by
  obtain ⟨γ, h0, h1, h2⟩ := t
  dsimp only at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simp only [src1]; rw [← h1, ← h2, ff11]
  · simp only [tgt1]; rw [← h1, ← h0, ff00]
  · simp only [tgt1, src1]; rw [← h0, ← h2, ff01]

lemma s0v_src (x : S.obj 0) : src1 S (s0v S x) = x := S.face_degen_eq_right 0 ⟨0, by omega⟩ x
lemma s0v_tgt (x : S.obj 0) : tgt1 S (s0v S x) = x := S.face_degen_eq_left 0 ⟨0, by omega⟩ x

lemma tri_refl (f : S.obj 1) : Tri S f f (s0v S (src1 S f)) :=
  ⟨S.degen 1 ⟨0, by omega⟩ f, S.face_degen_eq_left 1 ⟨0, by omega⟩ f,
    S.face_degen_eq_right 1 ⟨0, by omega⟩ f, S.face_degen_gt 0 ⟨0, by omega⟩ ⟨0, by omega⟩ (le_refl _) f⟩

lemma tri_lunit (f : S.obj 1) : Tri S (s0v S (tgt1 S f)) f f :=
  ⟨S.degen 1 ⟨1, by omega⟩ f, S.face_degen_lt 0 ⟨0, by omega⟩ ⟨0, by omega⟩ (le_refl _) f,
    S.face_degen_eq_left 1 ⟨1, by omega⟩ f, S.face_degen_eq_right 1 ⟨1, by omega⟩ f⟩

end Simp

section Kan
variable (X : KanComplex)

def spec {α : Type} (e01 e02 e03 e12 e13 e23 : α) (i : Fin 4) : α × α × α :=
  if i.val = 0 then (e23, e13, e12) else if i.val = 1 then (e23, e03, e02)
  else if i.val = 2 then (e13, e03, e01) else (e12, e02, e01)

lemma horn3 (k : Fin 4) (e01 e02 e03 e12 e13 e23 : X.obj 1) (γ : (i : Fin 4) → i ≠ k → X.obj 2)
    (hγ : ∀ i (h : i ≠ k), TF X.toSimplicialSet (γ i h) (spec e01 e02 e03 e12 e13 e23 i)) :
    ∃ δ, TF X.toSimplicialSet δ (spec e01 e02 e03 e12 e13 e23 k) := by
  have hc : HornCompat X.toSimplicialSet 2 k γ := by
    intro i j hij hi hj
    obtain ⟨i, hi3⟩ := i
    obtain ⟨j, hj3⟩ := j
    have A := hγ _ hi
    have B := hγ _ hj
    simp only at hij
    simp only [TF, spec, Fin.castSucc_mk, Fin.succ_mk] at A B ⊢
    interval_cases i <;> interval_cases j <;> simp at A B hij ⊢ <;>
      simp only [A.1, A.2.1, A.2.2, B.1, B.2.1, B.2.2]
  let H : Horn X.toSimplicialSet 2 k := ⟨γ, hc⟩
  let Fl := X.fill 2 k H
  have hω : ∀ i (hi : i ≠ k), X.face 2 i Fl.simplex = γ i hi := fun i hi => Fl.fills i hi
  refine ⟨X.face 2 k Fl.simplex, ?_⟩
  obtain ⟨k, hk⟩ := k
  have g : ∀ i (hi : i < 4), i ≠ k → TF X.toSimplicialSet (X.face 2 ⟨i, hi⟩ Fl.simplex)
      (spec e01 e02 e03 e12 e13 e23 ⟨i, hi⟩) := by
    intro i hi hik
    have hne : (⟨i, hi⟩ : Fin 4) ≠ ⟨k, hk⟩ := by simp [Fin.ext_iff]; omega
    rw [hω ⟨i, hi⟩ hne]
    exact hγ _ hne
  interval_cases k
  · have g1 := g 1 (by omega) (by omega)
    have g2 := g 2 (by omega) (by omega)
    have g3 := g 3 (by omega) (by omega)
    simp only [TF, spec] at g1 g2 g3 ⊢
    simp at g1 g2 g3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · have f := FF X.toSimplicialSet 0 0 (by omega) (by omega) Fl.simplex; simp at f; rw [← f]; exact g1.1
    · have f := FF X.toSimplicialSet 0 1 (by omega) (by omega) Fl.simplex; simp at f; rw [← f]; exact g2.1
    · have f := FF X.toSimplicialSet 0 2 (by omega) (by omega) Fl.simplex; simp at f; rw [← f]; exact g3.1
  · have g0 := g 0 (by omega) (by omega)
    have g2 := g 2 (by omega) (by omega)
    have g3 := g 3 (by omega) (by omega)
    simp only [TF, spec] at g0 g2 g3 ⊢
    simp at g0 g2 g3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · have f := FF X.toSimplicialSet 0 0 (by omega) (by omega) Fl.simplex; simp at f; rw [f]; exact g0.1
    · have f := FF X.toSimplicialSet 1 1 (by omega) (by omega) Fl.simplex; simp at f; rw [← f]; exact g2.2.1
    · have f := FF X.toSimplicialSet 1 2 (by omega) (by omega) Fl.simplex; simp at f; rw [← f]; exact g3.2.1
  · have g0 := g 0 (by omega) (by omega)
    have g1 := g 1 (by omega) (by omega)
    have g3 := g 3 (by omega) (by omega)
    simp only [TF, spec] at g0 g1 g3 ⊢
    simp at g0 g1 g3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · have f := FF X.toSimplicialSet 0 1 (by omega) (by omega) Fl.simplex; simp at f; rw [f]; exact g0.2.1
    · have f := FF X.toSimplicialSet 1 1 (by omega) (by omega) Fl.simplex; simp at f; rw [f]; exact g1.2.1
    · have f := FF X.toSimplicialSet 2 2 (by omega) (by omega) Fl.simplex; simp at f; rw [← f]; exact g3.2.2
  · have g0 := g 0 (by omega) (by omega)
    have g1 := g 1 (by omega) (by omega)
    have g2 := g 2 (by omega) (by omega)
    simp only [TF, spec] at g0 g1 g2 ⊢
    simp at g0 g1 g2 ⊢
    refine ⟨?_, ?_, ?_⟩
    · have f := FF X.toSimplicialSet 0 2 (by omega) (by omega) Fl.simplex; simp at f; rw [f]; exact g0.2.2
    · have f := FF X.toSimplicialSet 1 2 (by omega) (by omega) Fl.simplex; simp at f; rw [f]; exact g1.2.2
    · have f := FF X.toSimplicialSet 2 2 (by omega) (by omega) Fl.simplex; simp at f; rw [f]; exact g2.2.2

end Kan

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Kan2
variable (X : KanComplex)

lemma fill21 (f g : X.obj 1) (h : tgt1 X.toSimplicialSet f = src1 X.toSimplicialSet g) :
    ∃ h', Tri X.toSimplicialSet g h' f := by
  let fv : (i : Fin 3) → i ≠ ⟨1, by omega⟩ → X.obj 1 := fun i _ => if i.val = 0 then g else f
  have hc : HornCompat X.toSimplicialSet 1 ⟨1, by omega⟩ fv := by
    intro i j hij hi hj
    obtain ⟨i, hi2⟩ := i
    obtain ⟨j, hj2⟩ := j
    simp only [Fin.le_def] at hij
    simp only [Fin.castSucc_mk, Fin.succ_mk, ne_eq, Fin.mk.injEq] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [fv, tgt1, src1]
  let Fl := X.fill 1 ⟨1, by omega⟩ ⟨fv, hc⟩
  refine ⟨X.face 1 ⟨1, by omega⟩ Fl.simplex, Fl.simplex, ?_, rfl, ?_⟩
  · exact Fl.fills ⟨0, by omega⟩ (by simp)
  · exact Fl.fills ⟨2, by omega⟩ (by simp)

lemma fill20 (f h' : X.obj 1) (hs : src1 X.toSimplicialSet f = src1 X.toSimplicialSet h') :
    ∃ g, Tri X.toSimplicialSet g h' f := by
  let fv : (i : Fin 3) → i ≠ ⟨0, by omega⟩ → X.obj 1 := fun i _ => if i.val = 1 then h' else f
  have hc : HornCompat X.toSimplicialSet 1 ⟨0, by omega⟩ fv := by
    intro i j hij hi hj
    obtain ⟨i, hi2⟩ := i
    obtain ⟨j, hj2⟩ := j
    simp only [Fin.le_def] at hij
    simp only [Fin.castSucc_mk, Fin.succ_mk, ne_eq, Fin.mk.injEq] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all [fv, tgt1, src1]
  let Fl := X.fill 1 ⟨0, by omega⟩ ⟨fv, hc⟩
  refine ⟨X.face 1 ⟨0, by omega⟩ Fl.simplex, Fl.simplex, rfl, ?_, ?_⟩
  · exact Fl.fills ⟨1, by omega⟩ (by simp)
  · exact Fl.fills ⟨2, by omega⟩ (by simp)

lemma spec_tf (γ : X.obj 2) (g h f : X.obj 1) (t : TF X.toSimplicialSet γ (g, h, f)) (i : Fin 4)
    (e01 e02 e03 e12 e13 e23 : X.obj 1) (hs : spec e01 e02 e03 e12 e13 e23 i = (g, h, f)) :
    TF X.toSimplicialSet γ (spec e01 e02 e03 e12 e13 e23 i) := by rw [hs]; exact t

lemma h3 (k : Fin 4) (e01 e02 e03 e12 e13 e23 : X.obj 1)
    (t0 : k ≠ 0 → Tri X.toSimplicialSet e23 e13 e12)
    (t1 : k ≠ 1 → Tri X.toSimplicialSet e23 e03 e02)
    (t2 : k ≠ 2 → Tri X.toSimplicialSet e13 e03 e01)
    (t3 : k ≠ 3 → Tri X.toSimplicialSet e12 e02 e01) :
    Tri X.toSimplicialSet (spec e01 e02 e03 e12 e13 e23 k).1 (spec e01 e02 e03 e12 e13 e23 k).2.1
      (spec e01 e02 e03 e12 e13 e23 k).2.2 := by
  classical
  have ex : ∀ i : Fin 4, i ≠ k → ∃ γ, TF X.toSimplicialSet γ (spec e01 e02 e03 e12 e13 e23 i) := by
    intro i hik
    obtain ⟨i, hi⟩ := i
    interval_cases i
    · exact t0 (fun h => hik (by rw [h]; rfl))
    · exact t1 (fun h => hik (by rw [h]; rfl))
    · exact t2 (fun h => hik (by rw [h]; rfl))
    · exact t3 (fun h => hik (by rw [h]; rfl))
  obtain ⟨δ, hδ⟩ := horn3 X k e01 e02 e03 e12 e13 e23 (fun i h => Classical.choose (ex i h))
    (fun i h => Classical.choose_spec (ex i h))
  exact ⟨δ, hδ⟩

end Kan2

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Hp
variable (X : KanComplex)

lemma hp_symm (σ τ : X.obj 1) (v : X.obj 0) (α : Tri X.toSimplicialSet τ σ (s0v X.toSimplicialSet v)) :
    Tri X.toSimplicialSet σ τ (s0v X.toSimplicialSet v) := by
  have hv := tri_vert X.toSimplicialSet α
  rw [s0v_tgt] at hv
  have r1 := tri_refl X.toSimplicialSet τ
  rw [← hv.2.2] at r1
  have r2 := tri_refl X.toSimplicialSet (s0v X.toSimplicialSet v)
  rw [s0v_src] at r2
  have := h3 X 2 (s0v X.toSimplicialSet v) (s0v X.toSimplicialSet v) τ (s0v X.toSimplicialSet v) σ τ
    (fun _ => α) (fun _ => r1) (fun h => absurd rfl h) (fun _ => r2)
  simpa [spec] using this

lemma hp_trans (σ τ ρ : X.obj 1) (v : X.obj 0) (α : Tri X.toSimplicialSet τ σ (s0v X.toSimplicialSet v))
    (β : Tri X.toSimplicialSet ρ τ (s0v X.toSimplicialSet v)) :
    Tri X.toSimplicialSet ρ σ (s0v X.toSimplicialSet v) := by
  have r2 := tri_refl X.toSimplicialSet (s0v X.toSimplicialSet v)
  rw [s0v_src] at r2
  have := h3 X 1 (s0v X.toSimplicialSet v) (s0v X.toSimplicialSet v) σ (s0v X.toSimplicialSet v) τ ρ
    (fun _ => β) (fun h => absurd rfl h) (fun _ => α) (fun _ => r2)
  simpa [spec] using this

lemma W1 (g h f h' f' : X.obj 1) (v : X.obj 0) (A : Tri X.toSimplicialSet g h f)
    (B : Tri X.toSimplicialSet g h' f') (C : Tri X.toSimplicialSet f' f (s0v X.toSimplicialSet v)) :
    Tri X.toSimplicialSet h' h (s0v X.toSimplicialSet v) := by
  have := h3 X 2 (s0v X.toSimplicialSet v) f h f' h' g
    (fun _ => B) (fun _ => A) (fun h => absurd rfl h) (fun _ => C)
  simpa [spec] using this

lemma W2 (g h f g' h' : X.obj 1) (A : Tri X.toSimplicialSet g h f)
    (B : Tri X.toSimplicialSet g' h' f)
    (C : Tri X.toSimplicialSet g' g (s0v X.toSimplicialSet (tgt1 X.toSimplicialSet f))) :
    Tri X.toSimplicialSet h' h (s0v X.toSimplicialSet (src1 X.toSimplicialSet f)) := by
  have D := h3 X 2 f f h' (s0v X.toSimplicialSet (tgt1 X.toSimplicialSet f)) g g'
    (fun _ => C) (fun _ => B) (fun h => absurd rfl h) (fun _ => tri_lunit X.toSimplicialSet f)
  simp [spec] at D
  exact W1 X g h f h' f _ A D (tri_refl X.toSimplicialSet f)

lemma assoc3 (a b c t23 t12 t123 : X.obj 1) (A : Tri X.toSimplicialSet b t23 a)
    (B : Tri X.toSimplicialSet c t12 b) (C : Tri X.toSimplicialSet t12 t123 a) :
    Tri X.toSimplicialSet c t123 t23 := by
  have := h3 X 1 a t23 t123 b t12 c (fun _ => B) (fun h => absurd rfl h) (fun _ => C) (fun _ => A)
  simpa [spec] using this

end Hp

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Bis
variable (X : KanComplex)

lemma bh_iff (σ τ : KanBisection X.toSimplicialSet) : BisHomotopic X.toSimplicialSet σ τ ↔
    ∀ x, Tri X.toSimplicialSet (τ.sectionMap x) (σ.sectionMap x) (s0v X.toSimplicialSet x) := by
  constructor
  · intro h x; obtain ⟨a, h1, h2, h3⟩ := h x; exact ⟨a, h3, h2, h1⟩
  · intro h x; obtain ⟨a, h1, h2, h3⟩ := h x; exact ⟨a, h3, h2, h1⟩

lemma ic_iff (σ1 σ2 τ : KanBisection X.toSimplicialSet) : IsComposite X.toSimplicialSet σ1 σ2 τ ↔
    ∀ x, Tri X.toSimplicialSet (σ1.sectionMap (σ2.tgtBijection.toFun x)) (τ.sectionMap x)
      (σ2.sectionMap x) := by
  constructor
  · intro h x; obtain ⟨a, h1, h2, h3⟩ := h x; exact ⟨a, h2, h3, h1⟩
  · intro h x; obtain ⟨a, h1, h2, h3⟩ := h x; exact ⟨a, h3, h1, h2⟩

lemma compAt (σ1 σ2 : KanBisection X.toSimplicialSet) (x : X.obj 0) :
    ∃ h, Tri X.toSimplicialSet (σ1.sectionMap (σ2.tgtBijection.toFun x)) h (σ2.sectionMap x) :=
  fill21 X _ _ ((σ2.tgt_eq x).trans (σ1.src_eq _).symm)

noncomputable def compBis (σ1 σ2 : KanBisection X.toSimplicialSet) : KanBisection X.toSimplicialSet where
  sectionMap x := Classical.choose (compAt X σ1 σ2 x)
  src_eq x := (tri_vert _ (Classical.choose_spec (compAt X σ1 σ2 x))).1.trans (σ2.src_eq x)
  tgtBijection := (autGroupStruct _).mul σ1.tgtBijection σ2.tgtBijection
  tgt_eq x := (tri_vert _ (Classical.choose_spec (compAt X σ1 σ2 x))).2.1.trans (σ1.tgt_eq _)

lemma compBis_spec (σ1 σ2 : KanBisection X.toSimplicialSet) :
    IsComposite X.toSimplicialSet σ1 σ2 (compBis X σ1 σ2) :=
  (ic_iff X _ _ _).2 (fun x => Classical.choose_spec (compAt X σ1 σ2 x))

lemma invAt (σ : KanBisection X.toSimplicialSet) (x : X.obj 0) :
    ∃ g, Tri X.toSimplicialSet g (s0v X.toSimplicialSet x) (σ.sectionMap x) :=
  fill20 X _ _ ((σ.src_eq x).trans (s0v_src _ x).symm)

noncomputable def invPre (σ : KanBisection X.toSimplicialSet) (x : X.obj 0) : X.obj 1 :=
  Classical.choose (invAt X σ x)

lemma invPre_spec (σ : KanBisection X.toSimplicialSet) (x : X.obj 0) :
    Tri X.toSimplicialSet (invPre X σ x) (s0v X.toSimplicialSet x) (σ.sectionMap x) :=
  Classical.choose_spec (invAt X σ x)

noncomputable def invBis (σ : KanBisection X.toSimplicialSet) : KanBisection X.toSimplicialSet where
  sectionMap y := invPre X σ (σ.tgtBijection.invFun y)
  src_eq y := by
    have := (tri_vert _ (invPre_spec X σ (σ.tgtBijection.invFun y))).2.2
    refine this.symm.trans ?_
    exact (σ.tgt_eq _).trans (σ.tgtBijection.right_inv y)
  tgtBijection := (autGroupStruct _).inv σ.tgtBijection
  tgt_eq y := by
    have := (tri_vert _ (invPre_spec X σ (σ.tgtBijection.invFun y))).2.1
    exact this.symm.trans (s0v_tgt _ _)

lemma bh_refl (σ : KanBisection X.toSimplicialSet) : BisHomotopic X.toSimplicialSet σ σ := by
  rw [bh_iff]; intro x
  have := tri_refl X.toSimplicialSet (σ.sectionMap x)
  have e : src1 X.toSimplicialSet (σ.sectionMap x) = x := σ.src_eq x
  rw [e] at this; exact this

lemma bh_symm (σ τ : KanBisection X.toSimplicialSet) (h : BisHomotopic X.toSimplicialSet σ τ) :
    BisHomotopic X.toSimplicialSet τ σ := by
  rw [bh_iff] at h ⊢; intro x; exact hp_symm X _ _ x (h x)

lemma bh_trans (σ τ ρ : KanBisection X.toSimplicialSet) (h1 : BisHomotopic X.toSimplicialSet σ τ)
    (h2 : BisHomotopic X.toSimplicialSet τ ρ) : BisHomotopic X.toSimplicialSet σ ρ := by
  rw [bh_iff] at h1 h2 ⊢; intro x; exact hp_trans X _ _ _ x (h1 x) (h2 x)

lemma bh_tgt (σ τ : KanBisection X.toSimplicialSet) (h : BisHomotopic X.toSimplicialSet σ τ) :
    σ.tgtBijection = τ.tgtBijection := by
  apply bij_ext; intro x
  rw [bh_iff] at h
  have := (tri_vert _ (h x)).2.1
  rw [← σ.tgt_eq, ← τ.tgt_eq]; exact this

lemma wd (σ1 σ1' σ2 σ2' τ τ' : KanBisection X.toSimplicialSet)
    (h1 : BisHomotopic X.toSimplicialSet σ1 σ1') (h2 : BisHomotopic X.toSimplicialSet σ2 σ2')
    (c : IsComposite X.toSimplicialSet σ1 σ2 τ) (c' : IsComposite X.toSimplicialSet σ1' σ2' τ') :
    BisHomotopic X.toSimplicialSet τ τ' := by
  have hy := bh_tgt X _ _ h2
  rw [bh_iff] at h1 h2 ⊢
  rw [ic_iff] at c c'
  intro x
  have γ := c x
  have γ' := c' x
  rw [← hy] at γ'
  have α2 := h2 x
  have α1 := h1 (σ2.tgtBijection.toFun x)
  have ht : tgt1 X.toSimplicialSet (σ2'.sectionMap x) = σ2.tgtBijection.toFun x := by
    rw [hy]; exact σ2'.tgt_eq x
  obtain ⟨c0, hc0⟩ := fill21 X (σ2'.sectionMap x) (σ1.sectionMap (σ2.tgtBijection.toFun x))
    (ht.trans (σ1.src_eq _).symm)
  have s1 := W1 X _ _ _ _ _ x γ hc0 α2
  have α1' : Tri X.toSimplicialSet (σ1'.sectionMap (σ2.tgtBijection.toFun x))
      (σ1.sectionMap (σ2.tgtBijection.toFun x))
      (s0v X.toSimplicialSet (tgt1 X.toSimplicialSet (σ2'.sectionMap x))) := by rw [ht]; exact α1
  have s2 := W2 X _ _ _ _ _ hc0 γ' α1'
  have e : src1 X.toSimplicialSet (σ2'.sectionMap x) = x := σ2'.src_eq x
  rw [e] at s2
  exact hp_trans X _ _ _ x s1 s2

noncomputable def mulQ : BisGroup X → BisGroup X → BisGroup X :=
  Quot.lift₂ (fun a b => Quot.mk _ (compBis X a b))
    (fun a _ _ h => Quot.sound (wd X _ _ _ _ _ _ (bh_refl X a) h (compBis_spec X _ _) (compBis_spec X _ _)))
    (fun _ _ b h => Quot.sound (wd X _ _ _ _ _ _ h (bh_refl X b) (compBis_spec X _ _) (compBis_spec X _ _)))

lemma mul_mk (σ1 σ2 τ : KanBisection X.toSimplicialSet) (h : IsComposite X.toSimplicialSet σ1 σ2 τ) :
    mulQ X (Quot.mk _ σ1) (Quot.mk _ σ2) = Quot.mk _ τ :=
  Quot.sound (wd X _ _ _ _ _ _ (bh_refl X _) (bh_refl X _) (compBis_spec X _ _) h)

noncomputable def oneQ : BisGroup X := Quot.mk _ (kanBisOne X.toSimplicialSet)

noncomputable def invQ (q : BisGroup X) : BisGroup X := Quot.mk _ (invBis X (Quot.out q))

lemma assocQ (a b c : BisGroup X) : mulQ X (mulQ X a b) c = mulQ X a (mulQ X b c) := by
  induction a using Quot.ind with | mk a => ?_
  induction b using Quot.ind with | mk b => ?_
  induction c using Quot.ind with | mk c => ?_
  show Quot.mk _ (compBis X (compBis X a b) c) = mulQ X (Quot.mk _ a) (Quot.mk _ (compBis X b c))
  rw [mul_mk X a (compBis X b c) (compBis X (compBis X a b) c)]
  rw [ic_iff]
  intro x
  have A := (ic_iff X _ _ _).1 (compBis_spec X b c) x
  have B := (ic_iff X _ _ _).1 (compBis_spec X a b) (c.tgtBijection.toFun x)
  have C := (ic_iff X _ _ _).1 (compBis_spec X (compBis X a b) c) x
  exact assoc3 X _ _ _ _ _ _ A B C

lemma one_mulQ (a : BisGroup X) : mulQ X (oneQ X) a = a := by
  induction a using Quot.ind with | mk a => ?_
  apply mul_mk
  rw [ic_iff]; intro x
  have := tri_lunit X.toSimplicialSet (a.sectionMap x)
  have e : tgt1 X.toSimplicialSet (a.sectionMap x) = a.tgtBijection.toFun x := a.tgt_eq x
  rw [e] at this; exact this

lemma mul_oneQ (a : BisGroup X) : mulQ X a (oneQ X) = a := by
  induction a using Quot.ind with | mk a => ?_
  apply mul_mk
  rw [ic_iff]; intro x
  have := tri_refl X.toSimplicialSet (a.sectionMap x)
  have e : src1 X.toSimplicialSet (a.sectionMap x) = x := a.src_eq x
  rw [e] at this; exact this

lemma inv_mulQ (q : BisGroup X) : mulQ X (invQ X q) q = oneQ X := by
  have hq : Quot.mk _ (Quot.out q) = q := Quot.out_eq q
  have e : mulQ X (invQ X q) q =
      mulQ X (Quot.mk _ (invBis X (Quot.out q))) (Quot.mk _ (Quot.out q)) := by rw [hq]; rfl
  rw [e]
  apply mul_mk
  rw [ic_iff]; intro x
  show Tri _ (invPre X (Quot.out q) ((Quot.out q).tgtBijection.invFun
    ((Quot.out q).tgtBijection.toFun x))) _ _
  rw [(Quot.out q).tgtBijection.left_inv]
  exact invPre_spec X _ x

lemma mul_invQ (a : BisGroup X) : mulQ X a (invQ X a) = oneQ X := by
  have e1 := inv_mulQ X (invQ X a)
  calc mulQ X a (invQ X a) = mulQ X (oneQ X) (mulQ X a (invQ X a)) := (one_mulQ X _).symm
    _ = mulQ X (mulQ X (invQ X (invQ X a)) (invQ X a)) (mulQ X a (invQ X a)) := by rw [e1]
    _ = mulQ X (invQ X (invQ X a)) (mulQ X (mulQ X (invQ X a) a) (invQ X a)) := by
        rw [assocQ, assocQ]
    _ = oneQ X := by rw [inv_mulQ, one_mulQ, inv_mulQ]

noncomputable def GXs : GroupStruct (BisGroup X) where
  mul := mulQ X
  one := oneQ X
  inv := invQ X
  mul_assoc := assocQ X
  one_mul := one_mulQ X
  mul_one := mul_oneQ X
  mul_left_inv := inv_mulQ X
  mul_right_inv := mul_invQ X

noncomputable def PhiH : GroupHom (GXs X) (autGroupStruct (X.obj 0)) where
  toFun := Quot.lift (fun σ => σ.tgtBijection) (fun a b h => bh_tgt X a b h)
  map_mul x y := by
    induction x using Quot.ind with | mk x => ?_
    induction y using Quot.ind with | mk y => ?_
    rfl
  map_one := rfl

lemma part2 :
      (∀ σ : KanBisection X.toSimplicialSet, BisHomotopic X.toSimplicialSet σ σ) ∧
      (∀ σ τ : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ τ → BisHomotopic X.toSimplicialSet τ σ) ∧
      (∀ σ τ ρ : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ τ → BisHomotopic X.toSimplicialSet τ ρ →
        BisHomotopic X.toSimplicialSet σ ρ) ∧
      (∀ σ τ : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ τ → σ.tgtBijection = τ.tgtBijection) ∧
      (∀ σ₁ σ₂ : KanBisection X.toSimplicialSet,
        ∃ τ : KanBisection X.toSimplicialSet, IsComposite X.toSimplicialSet σ₁ σ₂ τ) ∧
      (∀ σ₁ σ₁' σ₂ σ₂' τ τ' : KanBisection X.toSimplicialSet,
        BisHomotopic X.toSimplicialSet σ₁ σ₁' →
        BisHomotopic X.toSimplicialSet σ₂ σ₂' →
        IsComposite X.toSimplicialSet σ₁ σ₂ τ →
        IsComposite X.toSimplicialSet σ₁' σ₂' τ' →
        BisHomotopic X.toSimplicialSet τ τ') ∧
      (∃ (GX : GroupStruct (BisGroup X)) (Φ : GroupHom GX (autGroupStruct (X.obj 0))),
        GX.one = Quot.mk _ (kanBisOne X.toSimplicialSet) ∧
        (∀ σ₁ σ₂ τ : KanBisection X.toSimplicialSet,
          IsComposite X.toSimplicialSet σ₁ σ₂ τ →
          GX.mul (Quot.mk _ σ₁) (Quot.mk _ σ₂) = Quot.mk _ τ) ∧
        (∀ σ : KanBisection X.toSimplicialSet,
          Φ.toFun (Quot.mk _ σ) = σ.tgtBijection)) :=
  ⟨bh_refl X, bh_symm X, bh_trans X, bh_tgt X, fun a b => ⟨_, compBis_spec X a b⟩, wd X,
    ⟨GXs X, PhiH X, rfl, mul_mk X, fun _ => rfl⟩⟩

end Bis

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

lemma cf_val (n : ℕ) (r : Fin (n + 2)) (i : Fin (n + 1)) :
    (cosimpFace n r i).val = if i.val < r.val then i.val else i.val + 1 := by
  unfold cosimpFace; split_ifs <;> simp

lemma cd_val (n : ℕ) (r : Fin (n + 1)) (i : Fin (n + 2)) :
    (cosimpDegen n r i).val = if i.val ≤ r.val then i.val else i.val - 1 := by
  unfold cosimpDegen; split_ifs <;> simp

lemma F1 (n : ℕ) (i j : Fin (n + 2)) (hij : i.val ≤ j.val) (p : Fin (n + 1)) :
    cosimpFace (n + 1) j.succ (cosimpFace n i p) = cosimpFace (n + 1) i.castSucc (cosimpFace n j p) := by
  apply Fin.ext; simp only [cf_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega

lemma F2 (n : ℕ) (i j : Fin (n + 1)) (hij : i.val ≤ j.val) (p : Fin (n + 3)) :
    cosimpDegen n j (cosimpDegen (n + 1) i.castSucc p) = cosimpDegen n i (cosimpDegen (n + 1) j.succ p) := by
  apply Fin.ext; simp only [cd_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega

lemma F3 (n : ℕ) (i j : Fin (n + 1)) (hij : i.val ≤ j.val) (p : Fin (n + 2)) :
    cosimpDegen (n + 1) j.succ (cosimpFace (n + 1) i.castSucc.castSucc p) =
      cosimpFace n i.castSucc (cosimpDegen n j p) := by
  apply Fin.ext; simp only [cd_val, cf_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega

lemma F4 (n : ℕ) (i : Fin (n + 1)) (p : Fin (n + 1)) :
    cosimpDegen n i (cosimpFace n i.castSucc p) = p := by
  apply Fin.ext; simp only [cd_val, cf_val, Fin.val_castSucc]; split_ifs <;> omega

lemma F5 (n : ℕ) (i : Fin (n + 1)) (p : Fin (n + 1)) :
    cosimpDegen n i (cosimpFace n i.succ p) = p := by
  apply Fin.ext; simp only [cd_val, cf_val, Fin.val_succ]; split_ifs <;> omega

lemma F6 (n : ℕ) (i j : Fin (n + 1)) (hij : j.val ≤ i.val) (p : Fin (n + 2)) :
    cosimpDegen (n + 1) j.castSucc (cosimpFace (n + 1) i.succ.succ p) =
      cosimpFace n i.succ (cosimpDegen n j p) := by
  apply Fin.ext; simp only [cd_val, cf_val, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega

def Kobj (n : ℕ) : Type := Fin (n + 1) → Fin (n + 1) → Bool

def KS : SimplicialSet where
  obj := Kobj
  face n r x := fun a b => x (cosimpFace n r a) (cosimpFace n r b)
  degen n r x := fun a b => x (cosimpDegen n r a) (cosimpDegen n r b)
  face_face n i j hij x := by funext a b; simp only [F1 n i j hij]
  degen_degen n i j hij x := by funext a b; simp only [F2 n i j hij]
  face_degen_lt n i j hij x := by funext a b; simp only [F3 n i j hij]
  face_degen_eq_left n i x := by funext a b; simp only [F4]
  face_degen_eq_right n i x := by funext a b; simp only [F5]
  face_degen_gt n i j hij x := by funext a b; simp only [F6 n i j hij]

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

def loc {n : ℕ} (r a : Fin (n + 2)) : Fin (n + 1) :=
  ⟨if a.val < r.val then a.val else a.val - 1, by split_ifs <;> omega⟩

lemma loc_val {n : ℕ} (r a : Fin (n + 2)) : (loc r a).val = if a.val < r.val then a.val else a.val - 1 := rfl

lemma loc_face {n : ℕ} (r : Fin (n + 2)) (p : Fin (n + 1)) : loc r (cosimpFace n r p) = p := by
  apply Fin.ext; simp only [loc_val, cf_val]; split_ifs <;> omega

lemma face_loc {n : ℕ} (r a : Fin (n + 2)) (h : a ≠ r) : cosimpFace n r (loc r a) = a := by
  have h' : a.val ≠ r.val := fun e => h (Fin.ext e)
  apply Fin.ext; simp only [loc_val, cf_val]; split_ifs <;> omega

lemma fv_congr {X : SimplicialSet} {n : ℕ} {k : Fin (n + 2)} (H : Horn X n k) {r s : Fin (n + 2)}
    (h : r = s) (hr : r ≠ k) (hs : s ≠ k) : H.faceVal r hr = H.faceVal s hs := by subst h; rfl

lemma consK_lt (n : ℕ) (k : Fin (n + 2)) (H : Horn KS n k) (r r' : Fin (n + 2)) (hrr : r.val < r'.val)
    (hr : r ≠ k) (hr' : r' ≠ k) (a b : Fin (n + 2)) (ha : a ≠ r) (ha' : a ≠ r') (hb : b ≠ r)
    (hb' : b ≠ r') :
    H.faceVal r hr (loc r a) (loc r b) = H.faceVal r' hr' (loc r' a) (loc r' b) := by
  have ha1 : a.val ≠ r.val := fun e => ha (Fin.ext e)
  have ha2 : a.val ≠ r'.val := fun e => ha' (Fin.ext e)
  have hb1 : b.val ≠ r.val := fun e => hb (Fin.ext e)
  have hb2 : b.val ≠ r'.val := fun e => hb' (Fin.ext e)
  rcases n with _ | m
  · omega
  · let i : Fin (m + 2) := ⟨r.val, by omega⟩
    let j : Fin (m + 2) := ⟨r'.val - 1, by omega⟩
    have hic : i.castSucc = r := Fin.ext (by simp [i])
    have hjs : j.succ = r' := Fin.ext (by simp [j]; omega)
    have hik : i.castSucc ≠ k := by rw [hic]; exact hr
    have hjk : j.succ ≠ k := by rw [hjs]; exact hr'
    have e := H.compat i j (by simp [i, j]; omega) hik hjk
    rw [fv_congr H hic hik hr, fv_congr H hjs hjk hr'] at e
    have e2 := congrFun (congrFun e (loc i (loc r' a))) (loc i (loc r' b))
    change H.faceVal r' hr' (cosimpFace m i (loc i (loc r' a))) (cosimpFace m i (loc i (loc r' b))) =
      H.faceVal r hr (cosimpFace m j (loc i (loc r' a))) (cosimpFace m j (loc i (loc r' b))) at e2
    have c1 : ∀ c : Fin (m + 3), c ≠ r → c ≠ r' → cosimpFace m i (loc i (loc r' c)) = loc r' c := by
      intro c h1 h2
      have h1' : c.val ≠ r.val := fun e => h1 (Fin.ext e)
      have h2' : c.val ≠ r'.val := fun e => h2 (Fin.ext e)
      apply face_loc
      intro e; have := congrArg Fin.val e; simp only [loc_val, i] at this; split_ifs at this <;> omega
    have c2 : ∀ c : Fin (m + 3), c ≠ r → c ≠ r' → cosimpFace m j (loc i (loc r' c)) = loc r c := by
      intro c h1 h2
      have h1' : c.val ≠ r.val := fun e => h1 (Fin.ext e)
      have h2' : c.val ≠ r'.val := fun e => h2 (Fin.ext e)
      apply Fin.ext; simp only [cf_val, loc_val, i, j]; split_ifs <;> omega
    rw [c1 a ha ha', c1 b hb hb', c2 a ha ha', c2 b hb hb'] at e2
    exact e2.symm

lemma consK (n : ℕ) (k : Fin (n + 2)) (H : Horn KS n k) (r r' : Fin (n + 2))
    (hr : r ≠ k) (hr' : r' ≠ k) (a b : Fin (n + 2)) (ha : a ≠ r) (ha' : a ≠ r') (hb : b ≠ r)
    (hb' : b ≠ r') :
    H.faceVal r hr (loc r a) (loc r b) = H.faceVal r' hr' (loc r' a) (loc r' b) := by
  rcases lt_trichotomy r.val r'.val with h | h | h
  · exact consK_lt n k H r r' h hr hr' a b ha ha' hb hb'
  · have : r = r' := Fin.ext h
    subst this; rfl
  · exact (consK_lt n k H r' r h hr' hr a b ha' ha hb' hb).symm

open Classical in
noncomputable def fillK (n : ℕ) (k : Fin (n + 2)) (H : Horn KS n k) : KS.obj (n + 1) := fun a b =>
  if h : ∃ r : Fin (n + 2), r ≠ k ∧ a ≠ r ∧ b ≠ r then
    H.faceVal (Classical.choose h) (Classical.choose_spec h).1 (loc (Classical.choose h) a)
      (loc (Classical.choose h) b)
  else false

lemma fillK_spec (n : ℕ) (k : Fin (n + 2)) (H : Horn KS n k) (i : Fin (n + 2)) (hi : i ≠ k) :
    KS.face n i (fillK n k H) = H.faceVal i hi := by
  funext p q
  change fillK n k H (cosimpFace n i p) (cosimpFace n i q) = _
  have nf : ∀ p : Fin (n + 1), cosimpFace n i p ≠ i := by
    intro p e; have := congrArg Fin.val e; simp only [cf_val] at this; split_ifs at this <;> omega
  have hex : ∃ r : Fin (n + 2), r ≠ k ∧ cosimpFace n i p ≠ r ∧ cosimpFace n i q ≠ r :=
    ⟨i, hi, nf p, nf q⟩
  unfold fillK
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [consK n k H _ i hs.1 hi _ _ hs.2.1 (nf p) hs.2.2 (nf q), loc_face, loc_face]

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

noncomputable def KK : KanComplex where
  toSimplicialSet := KS
  fill n k H := ⟨fillK n k H, fun i hi => fillK_spec n k H i hi⟩

lemma f1 (a : Fin (0 + 1)) : a = 0 := Fin.ext (by have := a.isLt; show a.val = 0; omega)

lemma fin1_eq (x : KK.obj 0) : x = fun _ _ => x 0 0 := by
  funext a b; rw [f1 a, f1 b]

def tau2 : KanBisection KK.toSimplicialSet where
  sectionMap x := fun a b => if a = b then x 0 0 else !(x 0 0)
  src_eq x := by
    rw [fin1_eq x]; funext a b
    show (if cosimpFace 0 ⟨1, _⟩ a = cosimpFace 0 ⟨1, _⟩ b then x 0 0 else !(x 0 0)) = x 0 0
    rw [f1 a, f1 b, if_pos rfl]
  tgtBijection := (autGroupStruct _).one
  tgt_eq x := by
    rw [fin1_eq x]; funext a b
    show (if cosimpFace 0 ⟨0, _⟩ a = cosimpFace 0 ⟨0, _⟩ b then x 0 0 else !(x 0 0)) = x 0 0
    rw [f1 a, f1 b, if_pos rfl]

lemma one_val (x : KK.obj 0) (a b : Fin 2) : (kanBisOne KK.toSimplicialSet).sectionMap x a b = x 0 0 := by
  show x (cosimpDegen 0 ⟨0, _⟩ a) (cosimpDegen 0 ⟨0, _⟩ b) = x 0 0
  rw [f1 (cosimpDegen 0 ⟨0, _⟩ a), f1 (cosimpDegen 0 ⟨0, _⟩ b)]

lemma comp_one : IsComposite KK.toSimplicialSet (kanBisOne KK.toSimplicialSet)
    (kanBisOne KK.toSimplicialSet) (kanBisOne KK.toSimplicialSet) := by
  intro x
  refine ⟨fun _ _ => x 0 0, ?_, ?_, ?_⟩ <;> funext a b <;> rw [one_val] <;> rfl

lemma comp_tau2 : IsComposite KK.toSimplicialSet (kanBisOne KK.toSimplicialSet)
    (kanBisOne KK.toSimplicialSet) tau2 := by
  intro x
  refine ⟨fun a b => if (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) then !(x 0 0) else x 0 0,
    ?_, ?_, ?_⟩
  · funext a b; rw [one_val]
    show (if ((cosimpFace 1 ⟨2, _⟩ a).val = 0 ∧ (cosimpFace 1 ⟨2, _⟩ b).val = 2) ∨
      ((cosimpFace 1 ⟨2, _⟩ a).val = 2 ∧ (cosimpFace 1 ⟨2, _⟩ b).val = 0) then !(x 0 0) else x 0 0) = x 0 0
    have ha := a.isLt; have hb := b.isLt
    rw [if_neg]; simp only [cf_val]; split_ifs <;> simp_all <;> omega
  · funext a b; rw [one_val]
    show (if ((cosimpFace 1 ⟨0, _⟩ a).val = 0 ∧ (cosimpFace 1 ⟨0, _⟩ b).val = 2) ∨
      ((cosimpFace 1 ⟨0, _⟩ a).val = 2 ∧ (cosimpFace 1 ⟨0, _⟩ b).val = 0) then !(x 0 0) else x 0 0) = x 0 0
    have ha := a.isLt; have hb := b.isLt
    rw [if_neg]; simp only [cf_val]; split_ifs <;> simp_all <;> omega
  · funext a b
    show (if ((cosimpFace 1 ⟨1, _⟩ a).val = 0 ∧ (cosimpFace 1 ⟨1, _⟩ b).val = 2) ∨
      ((cosimpFace 1 ⟨1, _⟩ a).val = 2 ∧ (cosimpFace 1 ⟨1, _⟩ b).val = 0) then !(x 0 0) else x 0 0) =
      (if a = b then x 0 0 else !(x 0 0))
    simp only [cf_val]
    have ha := a.2; have hb := b.2
    by_cases hab : a = b
    · rw [if_pos hab, if_neg]; subst hab; split_ifs <;> simp_all <;> omega
    · rw [if_neg hab, if_pos]
      have : a.val ≠ b.val := fun e => hab (Fin.ext e)
      split_ifs <;> omega

lemma part4 : ∃ (K : KanComplex) (σ₁ σ₂ τ₁ τ₂ : KanBisection K.toSimplicialSet),
      IsComposite K.toSimplicialSet σ₁ σ₂ τ₁ ∧
      IsComposite K.toSimplicialSet σ₁ σ₂ τ₂ ∧
      τ₁.sectionMap ≠ τ₂.sectionMap := by
  refine ⟨KK, kanBisOne _, kanBisOne _, kanBisOne _, tau2, comp_one, comp_tau2, ?_⟩
  intro h
  have := congrFun (congrFun (congrFun h (fun _ _ => false)) 0) 1
  have h2 : tau2.sectionMap (fun _ _ => false) 0 1 = true := rfl
  have h3 := this.symm.trans (one_val _ 0 1)
  rw [h2] at h3
  exact absurd h3 (by decide)

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Nerve
variable (G : Groupoid)

lemma ns_ext {n : ℕ} {s t : NerveSimplex G n} (hv : ∀ i, s.vert i = t.vert i)
    (he : ∀ i j h, s.edge i j h = t.edge i j h) : s = t := by
  obtain ⟨v1, e1, _, _, _, _⟩ := s
  obtain ⟨v2, e2, _, _, _, _⟩ := t
  have : v1 = v2 := funext hv
  subst this
  have : e1 = e2 := by funext i j h; exact he i j h
  subst this
  rfl

lemma edge_congr {n : ℕ} (s : NerveSimplex G n) {i i' j j' : Fin (n + 1)} (hi : i = i') (hj : j = j')
    (h : i.val ≤ j.val) (h' : i'.val ≤ j'.val) : s.edge i j h = s.edge i' j' h' := by
  subst hi; subst hj; rfl

def NSS : SimplicialSet where
  obj := NerveSimplex G
  face := nerveFace G
  degen := nerveDegen G
  face_face n i j hij s := ns_ext G (fun p => by show s.vert _ = s.vert _; rw [F1 n i j hij])
    (fun p q h => edge_congr G s (F1 n i j hij p) (F1 n i j hij q) _ _)
  degen_degen n i j hij s := ns_ext G (fun p => by show s.vert _ = s.vert _; rw [F2 n i j hij])
    (fun p q h => edge_congr G s (F2 n i j hij p) (F2 n i j hij q) _ _)
  face_degen_lt n i j hij s := ns_ext G (fun p => by show s.vert _ = s.vert _; rw [F3 n i j hij])
    (fun p q h => edge_congr G s (F3 n i j hij p) (F3 n i j hij q) _ _)
  face_degen_eq_left n i s := ns_ext G (fun p => by show s.vert _ = s.vert _; rw [F4 n i])
    (fun p q h => edge_congr G s (F4 n i p) (F4 n i q) _ _)
  face_degen_eq_right n i s := ns_ext G (fun p => by show s.vert _ = s.vert _; rw [F5 n i])
    (fun p q h => edge_congr G s (F5 n i p) (F5 n i q) _ _)
  face_degen_gt n i j hij s := ns_ext G (fun p => by show s.vert _ = s.vert _; rw [F6 n i j hij])
    (fun p q h => edge_congr G s (F6 n i j hij p) (F6 n i j hij q) _ _)

open Classical in
noncomputable def gc (g f : G.Arr) : G.Arr := if h : G.src g = G.tgt f then G.comp g f h else g

lemma gc_eq {g f : G.Arr} (h : G.src g = G.tgt f) : gc G g f = G.comp g f h := by
  unfold gc; rw [dif_pos h]

lemma src_gc {g f : G.Arr} (h : G.src g = G.tgt f) : G.src (gc G g f) = G.src f := by
  rw [gc_eq G h, G.src_comp]
lemma tgt_gc {g f : G.Arr} (h : G.src g = G.tgt f) : G.tgt (gc G g f) = G.tgt g := by
  rw [gc_eq G h, G.tgt_comp]

lemma gc_assoc {h g f : G.Arr} (h1 : G.src h = G.tgt g) (h2 : G.src g = G.tgt f) :
    gc G (gc G h g) f = gc G h (gc G g f) := by
  rw [gc_eq G h1, gc_eq G h2, gc_eq G ((G.src_comp _ _ _).trans h2),
    gc_eq G (h1.trans (G.tgt_comp _ _ _).symm)]
  exact G.comp_assoc _ _ _ _ _

lemma gc_unit_right (f : G.Arr) (m : G.Obj) (hm : m = G.src f) : gc G f (G.unit m) = f := by
  subst hm; rw [gc_eq G (G.tgt_unit _).symm]; exact G.comp_unit_right f

lemma gc_unit_left (f : G.Arr) (m : G.Obj) (hm : m = G.tgt f) : gc G (G.unit m) f = f := by
  subst hm; rw [gc_eq G (G.src_unit _)]; exact G.comp_unit_left f

lemma gc_inv_left (f : G.Arr) : gc G (G.inv f) f = G.unit (G.src f) := by
  rw [gc_eq G (G.src_inv f)]; exact G.comp_inv_left f

lemma gc_inv_right (f : G.Arr) : gc G f (G.inv f) = G.unit (G.tgt f) := by
  rw [gc_eq G (G.tgt_inv f).symm]; exact G.comp_inv_right f

lemma cancel_right {x y f : G.Arr} (hx : G.src x = G.tgt f) (hy : G.src y = G.tgt f)
    (h : gc G x f = gc G y f) : x = y := by
  have e1 : gc G (gc G x f) (G.inv f) = x := by
    rw [gc_assoc G hx (G.tgt_inv f).symm, gc_inv_right, gc_unit_right G x _ hx.symm]
  have e2 : gc G (gc G y f) (G.inv f) = y := by
    rw [gc_assoc G hy (G.tgt_inv f).symm, gc_inv_right, gc_unit_right G y _ hy.symm]
  rw [← e1, ← e2, h]

lemma cancel_left {x y f : G.Arr} (hx : G.src f = G.tgt x) (hy : G.src f = G.tgt y)
    (h : gc G f x = gc G f y) : x = y := by
  have e1 : gc G (G.inv f) (gc G f x) = x := by
    rw [← gc_assoc G (G.src_inv f) hx, gc_inv_left, gc_unit_left G x _ hx]
  have e2 : gc G (G.inv f) (gc G f y) = y := by
    rw [← gc_assoc G (G.src_inv f) hy, gc_inv_left, gc_unit_left G y _ hy]
  rw [← e1, ← e2, h]

lemma ns_comp {n : ℕ} (t : NerveSimplex G n) (i j l : Fin (n + 1)) (hij : i.val ≤ j.val)
    (hjl : j.val ≤ l.val) : gc G (t.edge j l hjl) (t.edge i j hij) = t.edge i l (le_trans hij hjl) := by
  rw [gc_eq G ((t.src_edge j l hjl).trans (t.tgt_edge i j hij).symm)]
  exact t.edge_comp i j l hij hjl

end Nerve

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section NerveFill
variable (G : Groupoid)

lemma loc_mono {n : ℕ} (r a c : Fin (n + 2)) (h : a.val ≤ c.val) : (loc r a).val ≤ (loc r c).val := by
  simp only [loc_val]; split_ifs <;> omega

lemma consN_lt (n : ℕ) (k : Fin (n + 2)) (H : Horn (NSS G) n k) (r r' : Fin (n + 2))
    (hrr : r.val < r'.val) (hr : r ≠ k) (hr' : r' ≠ k) (a c : Fin (n + 2)) (ha : a ≠ r) (ha' : a ≠ r')
    (hc : c ≠ r) (hc' : c ≠ r') :
    (H.faceVal r hr).vert (loc r a) = (H.faceVal r' hr').vert (loc r' a) ∧
    ∀ (h1 : (loc r a).val ≤ (loc r c).val) (h2 : (loc r' a).val ≤ (loc r' c).val),
      (H.faceVal r hr).edge (loc r a) (loc r c) h1 = (H.faceVal r' hr').edge (loc r' a) (loc r' c) h2 := by
  have ha1 : a.val ≠ r.val := fun e => ha (Fin.ext e)
  have ha2 : a.val ≠ r'.val := fun e => ha' (Fin.ext e)
  have hc1 : c.val ≠ r.val := fun e => hc (Fin.ext e)
  have hc2 : c.val ≠ r'.val := fun e => hc' (Fin.ext e)
  rcases n with _ | m
  · omega
  · let i : Fin (m + 2) := ⟨r.val, by omega⟩
    let j : Fin (m + 2) := ⟨r'.val - 1, by omega⟩
    have hic : i.castSucc = r := Fin.ext (by simp [i])
    have hjs : j.succ = r' := Fin.ext (by simp [j]; omega)
    have hik : i.castSucc ≠ k := by rw [hic]; exact hr
    have hjk : j.succ ≠ k := by rw [hjs]; exact hr'
    have e := H.compat i j (by simp [i, j]; omega) hik hjk
    rw [fv_congr H hic hik hr, fv_congr H hjs hjk hr'] at e
    have c1 : ∀ x : Fin (m + 3), x ≠ r → x ≠ r' → cosimpFace m i (loc i (loc r' x)) = loc r' x := by
      intro x h1 h2
      have h1' : x.val ≠ r.val := fun e => h1 (Fin.ext e)
      have h2' : x.val ≠ r'.val := fun e => h2 (Fin.ext e)
      apply face_loc
      intro e; have := congrArg Fin.val e; simp only [loc_val, i] at this; split_ifs at this <;> omega
    have c2 : ∀ x : Fin (m + 3), x ≠ r → x ≠ r' → cosimpFace m j (loc i (loc r' x)) = loc r x := by
      intro x h1 h2
      have h1' : x.val ≠ r.val := fun e => h1 (Fin.ext e)
      have h2' : x.val ≠ r'.val := fun e => h2 (Fin.ext e)
      apply Fin.ext; simp only [cf_val, loc_val, i, j]; split_ifs <;> omega
    constructor
    · have e2 := congrArg (fun s => NerveSimplex.vert s (loc i (loc r' a))) e
      change (H.faceVal r' hr').vert (cosimpFace m i (loc i (loc r' a))) =
        (H.faceVal r hr).vert (cosimpFace m j (loc i (loc r' a))) at e2
      rw [c1 a ha ha', c2 a ha ha'] at e2
      exact e2.symm
    · intro h1 h2
      have hm := loc_mono i (loc r' a) (loc r' c) h2
      have e2 := congrArg (fun s => NerveSimplex.edge s (loc i (loc r' a)) (loc i (loc r' c)) hm) e
      change (H.faceVal r' hr').edge (cosimpFace m i (loc i (loc r' a))) (cosimpFace m i (loc i (loc r' c))) _ =
        (H.faceVal r hr).edge (cosimpFace m j (loc i (loc r' a))) (cosimpFace m j (loc i (loc r' c))) _ at e2
      exact (edge_congr G _ (c2 a ha ha').symm (c2 c hc hc').symm h1 _).trans
        (e2.symm.trans (edge_congr G _ (c1 a ha ha') (c1 c hc hc') _ h2))

lemma consN (n : ℕ) (k : Fin (n + 2)) (H : Horn (NSS G) n k) (r r' : Fin (n + 2))
    (hr : r ≠ k) (hr' : r' ≠ k) (a c : Fin (n + 2)) (ha : a ≠ r) (ha' : a ≠ r')
    (hc : c ≠ r) (hc' : c ≠ r') :
    (H.faceVal r hr).vert (loc r a) = (H.faceVal r' hr').vert (loc r' a) ∧
    ∀ (h1 : (loc r a).val ≤ (loc r c).val) (h2 : (loc r' a).val ≤ (loc r' c).val),
      (H.faceVal r hr).edge (loc r a) (loc r c) h1 = (H.faceVal r' hr').edge (loc r' a) (loc r' c) h2 := by
  rcases lt_trichotomy r.val r'.val with h | h | h
  · exact consN_lt G n k H r r' h hr hr' a c ha ha' hc hc'
  · have : r = r' := Fin.ext h
    subst this; exact ⟨rfl, fun _ _ => rfl⟩
  · have := consN_lt G n k H r' r h hr' hr a c ha' ha hc' hc
    exact ⟨this.1.symm, fun h1 h2 => (this.2 h2 h1).symm⟩

end NerveFill

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

lemma pick3 (N x y : ℕ) (hN : 3 ≤ N) : ∃ r, r < N ∧ r ≠ x ∧ r ≠ y := by
  by_cases h0 : 0 ≠ x ∧ 0 ≠ y
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ x ∧ 1 ≠ y
  · exact ⟨1, by omega, h1⟩
  exact ⟨2, by omega, by omega, by omega⟩

lemma pick4 (N x y z : ℕ) (hN : 4 ≤ N) : ∃ r, r < N ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z := by
  by_cases h0 : 0 ≠ x ∧ 0 ≠ y ∧ 0 ≠ z
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ x ∧ 1 ≠ y ∧ 1 ≠ z
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 2 ≠ x ∧ 2 ≠ y ∧ 2 ≠ z
  · exact ⟨2, by omega, h2⟩
  exact ⟨3, by omega, by omega, by omega, by omega⟩

lemma pick5 (N x y z w : ℕ) (hN : 5 ≤ N) : ∃ r, r < N ∧ r ≠ x ∧ r ≠ y ∧ r ≠ z ∧ r ≠ w := by
  by_cases h0 : 0 ≠ x ∧ 0 ≠ y ∧ 0 ≠ z ∧ 0 ≠ w
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ x ∧ 1 ≠ y ∧ 1 ≠ z ∧ 1 ≠ w
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 2 ≠ x ∧ 2 ≠ y ∧ 2 ≠ z ∧ 2 ≠ w
  · exact ⟨2, by omega, h2⟩
  by_cases h3 : 3 ≠ x ∧ 3 ≠ y ∧ 3 ≠ z ∧ 3 ≠ w
  · exact ⟨3, by omega, h3⟩
  exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩

section Cocyc
variable (G : Groupoid)

lemma cocyc4 (F : ℕ → ℕ → G.Arr) (k : ℕ) (hk : k ≤ 3)
    (hs : ∀ x y z, x < y → y < z → z ≤ 3 → G.src (F y z) = G.tgt (F x y))
    (hrel : ∀ x y z, x < y → y < z → z ≤ 3 → (x = k ∨ y = k ∨ z = k) → F x z = gc G (F y z) (F x y)) :
    ∀ x y z, x < y → y < z → z ≤ 3 → F x z = gc G (F y z) (F x y) := by
  intro x y z hxy hyz hz
  by_cases hin : x = k ∨ y = k ∨ z = k
  · exact hrel x y z hxy hyz hz hin
  have r := fun a b c h1 h2 h3 h4 => hrel a b c h1 h2 h3 h4
  have s := fun a b c h1 h2 h3 => hs a b c h1 h2 h3
  interval_cases k
  · obtain rfl : x = 1 := by omega
    obtain rfl : y = 2 := by omega
    obtain rfl : z = 3 := by omega
    have e1 := r 0 1 2 (by omega) (by omega) (by omega) (by omega)
    have e2 := r 0 2 3 (by omega) (by omega) (by omega) (by omega)
    have e3 := r 0 1 3 (by omega) (by omega) (by omega) (by omega)
    apply cancel_right G (f := F 0 1) (s 0 1 3 (by omega) (by omega) (by omega))
      (by rw [src_gc G (s 1 2 3 (by omega) (by omega) (by omega))]; exact s 0 1 2 (by omega) (by omega) (by omega))
    rw [← e3, e2, e1, gc_assoc G (s 1 2 3 (by omega) (by omega) (by omega)) (s 0 1 2 (by omega) (by omega) (by omega))]
  · obtain rfl : x = 0 := by omega
    obtain rfl : y = 2 := by omega
    obtain rfl : z = 3 := by omega
    have e1 := r 0 1 2 (by omega) (by omega) (by omega) (by omega)
    have e2 := r 1 2 3 (by omega) (by omega) (by omega) (by omega)
    have e3 := r 0 1 3 (by omega) (by omega) (by omega) (by omega)
    rw [e1, ← gc_assoc G (s 1 2 3 (by omega) (by omega) (by omega)) (s 0 1 2 (by omega) (by omega) (by omega)), ← e2, e3]
  · obtain rfl : x = 0 := by omega
    obtain rfl : y = 1 := by omega
    obtain rfl : z = 3 := by omega
    have e1 := r 0 1 2 (by omega) (by omega) (by omega) (by omega)
    have e2 := r 1 2 3 (by omega) (by omega) (by omega) (by omega)
    have e3 := r 0 2 3 (by omega) (by omega) (by omega) (by omega)
    rw [e2, gc_assoc G (s 1 2 3 (by omega) (by omega) (by omega)) (s 0 1 2 (by omega) (by omega) (by omega)), ← e1, e3]
  · obtain rfl : x = 0 := by omega
    obtain rfl : y = 1 := by omega
    obtain rfl : z = 2 := by omega
    have e1 := r 0 1 3 (by omega) (by omega) (by omega) (by omega)
    have e2 := r 1 2 3 (by omega) (by omega) (by omega) (by omega)
    have e3 := r 0 2 3 (by omega) (by omega) (by omega) (by omega)
    apply cancel_left G (f := F 2 3) (s 0 2 3 (by omega) (by omega) (by omega))
      (by rw [tgt_gc G (s 0 1 2 (by omega) (by omega) (by omega))]; exact s 1 2 3 (by omega) (by omega) (by omega))
    rw [← e3, e1, e2, gc_assoc G (s 1 2 3 (by omega) (by omega) (by omega)) (s 0 1 2 (by omega) (by omega) (by omega))]

end Cocyc

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Fill2
variable (G : Groupoid) (n : ℕ) (k : Fin (n + 2)) (H : Horn (NSS G) n k)

lemma exV (hn : 1 ≤ n) (a : Fin (n + 2)) : ∃ r : Fin (n + 2), r ≠ k ∧ a ≠ r := by
  obtain ⟨r, hr, h1, h2⟩ := pick3 (n + 2) k.val a.val (by omega)
  exact ⟨⟨r, hr⟩, fun e => h1 (by rw [← e]), fun e => h2 (by rw [e])⟩

lemma exE (hn : 2 ≤ n) (a c : Fin (n + 2)) : ∃ r : Fin (n + 2), r ≠ k ∧ a ≠ r ∧ c ≠ r := by
  obtain ⟨r, hr, h1, h2, h3⟩ := pick4 (n + 2) k.val a.val c.val (by omega)
  exact ⟨⟨r, hr⟩, fun e => h1 (by rw [← e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩

noncomputable def rV (hn : 1 ≤ n) (a : Fin (n + 2)) : G.Obj :=
  (H.faceVal (Classical.choose (exV n k hn a)) (Classical.choose_spec (exV n k hn a)).1).vert
    (loc (Classical.choose (exV n k hn a)) a)

lemma rV_eq (hn : 1 ≤ n) (a r : Fin (n + 2)) (hr : r ≠ k) (ha : a ≠ r) :
    rV G n k H hn a = (H.faceVal r hr).vert (loc r a) :=
  (consN G n k H _ r _ hr a a (Classical.choose_spec (exV n k hn a)).2 ha
    (Classical.choose_spec (exV n k hn a)).2 ha).1

noncomputable def rE (hn : 2 ≤ n) (a c : Fin (n + 2)) (h : a.val ≤ c.val) : G.Arr :=
  (H.faceVal (Classical.choose (exE n k hn a c)) (Classical.choose_spec (exE n k hn a c)).1).edge
    (loc (Classical.choose (exE n k hn a c)) a) (loc (Classical.choose (exE n k hn a c)) c)
    (loc_mono _ a c h)

lemma rE_eq (hn : 2 ≤ n) (a c r : Fin (n + 2)) (h : a.val ≤ c.val) (hr : r ≠ k) (ha : a ≠ r)
    (hc : c ≠ r) : rE G n k H hn a c h = (H.faceVal r hr).edge (loc r a) (loc r c) (loc_mono r a c h) :=
  (consN G n k H _ r _ hr a c (Classical.choose_spec (exE n k hn a c)).2.1 ha
    (Classical.choose_spec (exE n k hn a c)).2.2 hc).2 _ _

lemma src_rE (hn : 2 ≤ n) (a c : Fin (n + 2)) (h : a.val ≤ c.val) :
    G.src (rE G n k H hn a c h) = rV G n k H (by omega) a := by
  have hs := Classical.choose_spec (exE n k hn a c)
  rw [rE_eq G n k H hn a c _ h hs.1 hs.2.1 hs.2.2]
  exact (NerveSimplex.src_edge (G := G) (H.faceVal _ hs.1) _ _ _).trans
    (rV_eq G n k H (by omega) a _ hs.1 hs.2.1).symm

lemma tgt_rE (hn : 2 ≤ n) (a c : Fin (n + 2)) (h : a.val ≤ c.val) :
    G.tgt (rE G n k H hn a c h) = rV G n k H (by omega) c := by
  have hs := Classical.choose_spec (exE n k hn a c)
  rw [rE_eq G n k H hn a c _ h hs.1 hs.2.1 hs.2.2]
  exact (NerveSimplex.tgt_edge (G := G) (H.faceVal _ hs.1) _ _ _).trans
    (rV_eq G n k H (by omega) c _ hs.1 hs.2.2).symm

lemma rE_comp_face (hn : 2 ≤ n) (a b c r : Fin (n + 2)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val)
    (hr : r ≠ k) (ha : a ≠ r) (hb : b ≠ r) (hc : c ≠ r) :
    gc G (rE G n k H hn b c hbc) (rE G n k H hn a b hab) = rE G n k H hn a c (le_trans hab hbc) := by
  rw [rE_eq G n k H hn b c r hbc hr hb hc, rE_eq G n k H hn a b r hab hr ha hb,
    rE_eq G n k H hn a c r _ hr ha hc]
  exact ns_comp G _ _ _ _ _ _

lemma rE_comp (hn : 2 ≤ n) (a b c : Fin (n + 2)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    gc G (rE G n k H hn b c hbc) (rE G n k H hn a b hab) = rE G n k H hn a c (le_trans hab hbc) := by
  by_cases hx : ∃ r : Fin (n + 2), r ≠ k ∧ a ≠ r ∧ b ≠ r ∧ c ≠ r
  · obtain ⟨r, hr, ha, hb, hc⟩ := hx
    exact rE_comp_face G n k H hn a b c r hab hbc hr ha hb hc
  have hne : ∀ r : ℕ, r < n + 2 → r ≠ k.val → r ≠ a.val → r ≠ b.val → r = c.val := by
    intro r hr h1 h2 h3
    by_contra h4
    exact hx ⟨⟨r, hr⟩, fun e => h1 (by rw [← e]), fun e => h2 (by rw [e]),
      fun e => h3 (by rw [e]), fun e => h4 (by rw [e])⟩
  have hn2 : n = 2 := by
    by_contra hn2
    obtain ⟨r, hr, h1, h2, h3, h4⟩ := pick5 (n + 2) k.val a.val b.val c.val (by omega)
    exact h4 (hne r hr h1 h2 h3)
  subst hn2
  have hab' : a.val < b.val := by
    by_contra h
    obtain ⟨r, hr, h1, h2, h3⟩ := pick4 4 k.val a.val c.val (by omega)
    exact h3 (hne r hr h1 h2 (by omega))
  have hbc' : b.val < c.val := by
    by_contra h
    obtain ⟨r, hr, h1, h2, h3⟩ := pick4 4 k.val a.val b.val (by omega)
    have := hne r hr h1 h2 h3; omega
  have hka : k.val ≠ a.val := by
    intro h
    obtain ⟨r, hr, h1, h2, h3⟩ := pick4 4 a.val b.val c.val (by omega)
    exact h3 (hne r hr (by omega) h1 h2)
  have hkb : k.val ≠ b.val := by
    intro h
    obtain ⟨r, hr, h1, h2, h3⟩ := pick4 4 a.val b.val c.val (by omega)
    exact h3 (hne r hr (by omega) h1 h2)
  have hkc : k.val ≠ c.val := by
    intro h
    obtain ⟨r, hr, h1, h2, h3⟩ := pick4 4 a.val b.val c.val (by omega)
    exact h3 (hne r hr (by omega) h1 h2)
  let F : ℕ → ℕ → G.Arr := fun x y =>
    if h : x < 4 ∧ y < 4 ∧ x ≤ y then rE G 2 k H hn ⟨x, h.1⟩ ⟨y, h.2.1⟩ h.2.2
    else G.unit (rV G 2 k H (by omega) a)
  have hF : ∀ x y (h : x < 4 ∧ y < 4 ∧ x ≤ y), F x y = rE G 2 k H hn ⟨x, h.1⟩ ⟨y, h.2.1⟩ h.2.2 :=
    fun x y h => dif_pos h
  have key := cocyc4 G F k.val (by omega)
    (by
      intro x y z hxy hyz hz
      rw [hF x y (by omega), hF y z (by omega), src_rE, tgt_rE])
    (by
      intro x y z hxy hyz hz hin
      rw [hF x y (by omega), hF y z (by omega), hF x z (by omega)]
      obtain ⟨r, hr, h1, h2, h3⟩ := pick4 4 x y z (by omega)
      have hrk : r ≠ k.val := by omega
      symm
      exact rE_comp_face G 2 k H hn _ _ _ ⟨r, hr⟩ _ _ (fun e => hrk (congrArg Fin.val e))
        (fun e => h1 (congrArg Fin.val e).symm) (fun e => h2 (congrArg Fin.val e).symm)
        (fun e => h3 (congrArg Fin.val e).symm))
    a.val b.val c.val hab' hbc' (by omega)
  rw [hF _ _ (by omega), hF _ _ (by omega), hF _ _ (by omega)] at key
  exact key.symm

noncomputable def fillN (hn : 2 ≤ n) : NerveSimplex G (n + 1) where
  vert := rV G n k H (by omega)
  edge a c h := rE G n k H hn a c h
  src_edge a c h := src_rE G n k H hn a c h
  tgt_edge a c h := tgt_rE G n k H hn a c h
  edge_refl a := by
    have hs := Classical.choose_spec (exE n k hn a a)
    rw [rE_eq G n k H hn a a _ _ hs.1 hs.2.1 hs.2.2]
    refine (NerveSimplex.edge_refl (G := G) (H.faceVal _ hs.1) _).trans ?_
    rw [rV_eq G n k H (by omega) a _ hs.1 hs.2.1]
  edge_comp a b c hab hbc := by
    rw [← gc_eq]; exact rE_comp G n k H hn a b c hab hbc

lemma fillN_spec (hn : 2 ≤ n) (i : Fin (n + 2)) (hi : i ≠ k) :
    nerveFace G n i (fillN G n k H hn) = H.faceVal i hi := by
  have nf : ∀ p : Fin (n + 1), cosimpFace n i p ≠ i := by
    intro p e; have := congrArg Fin.val e; simp only [cf_val] at this; split_ifs at this <;> omega
  apply ns_ext
  · intro p
    show rV G n k H (by omega) (cosimpFace n i p) = _
    rw [rV_eq G n k H (by omega) _ i hi (nf p), loc_face]
  · intro p q h
    have hpq : (cosimpFace n i p).val ≤ (cosimpFace n i q).val := by
      simp only [cf_val]; split_ifs <;> omega
    show rE G n k H hn (cosimpFace n i p) (cosimpFace n i q) hpq = _
    rw [rE_eq G n k H hn _ _ i _ hi (nf p) (nf q)]
    exact edge_congr G _ (loc_face i p) (loc_face i q) _ _

end Fill2

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Fill01
variable (G : Groupoid)

lemma ns1_ext {s t : NerveSimplex G 1} (h0 : s.vert 0 = t.vert 0) (h1 : s.vert 1 = t.vert 1)
    (h01 : s.edge 0 1 (by decide) = t.edge 0 1 (by decide)) : s = t := by
  have hv : ∀ i, s.vert i = t.vert i := by
    intro i; obtain ⟨i, hi⟩ := i
    interval_cases i
    · exact h0
    · exact h1
  apply ns_ext G hv
  intro i j h
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  by_cases hij : i = j
  · subst hij
    rw [NerveSimplex.edge_refl, NerveSimplex.edge_refl, hv]
  · have hi0 : i = 0 := by simp at h; omega
    have hj1 : j = 1 := by simp at h; omega
    subst hi0; subst hj1
    exact h01

noncomputable def mk2 (v0 v1 v2 : G.Obj) (a b c : G.Arr) (ha : G.src a = v0) (ha' : G.tgt a = v1)
    (hb : G.src b = v1) (hb' : G.tgt b = v2) (hc : c = gc G b a) : NerveSimplex G 2 where
  vert i := if i.val = 0 then v0 else if i.val = 1 then v1 else v2
  edge i j _ := if i.val = j.val then G.unit (if i.val = 0 then v0 else if i.val = 1 then v1 else v2)
    else if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 then b else c
  src_edge i j h := by
    have hsc : G.src c = v0 := by rw [hc, src_gc G (hb.trans ha'.symm), ha]
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    simp only at h ⊢
    interval_cases i <;> interval_cases j <;> simp_all [G.src_unit]
  tgt_edge i j h := by
    have htc : G.tgt c = v2 := by rw [hc, tgt_gc G (hb.trans ha'.symm), hb']
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j
    simp only at h ⊢
    interval_cases i <;> interval_cases j <;> simp_all [G.tgt_unit]
  edge_refl i := by simp
  edge_comp i j l hij hjl := by
    rw [← gc_eq]
    have hsc : G.src c = v0 := by rw [hc, src_gc G (hb.trans ha'.symm), ha]
    have htc : G.tgt c = v2 := by rw [hc, tgt_gc G (hb.trans ha'.symm), hb']
    obtain ⟨i, hi⟩ := i; obtain ⟨j, hj⟩ := j; obtain ⟨l, hl⟩ := l
    simp only at hij hjl ⊢
    interval_cases i <;> interval_cases j <;> interval_cases l <;> simp at hij hjl ⊢ <;>
    first
      | exact hc.symm
      | exact gc_unit_left G _ _ (G.tgt_unit _).symm
      | exact gc_unit_right G a v0 ha.symm
      | exact gc_unit_left G a v1 ha'.symm
      | exact gc_unit_right G b v1 hb.symm
      | exact gc_unit_left G b v2 hb'.symm
      | exact gc_unit_right G c v0 hsc.symm
      | exact gc_unit_left G c v2 htc.symm

end Fill01

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Fill01b
variable (G : Groupoid)

lemma fill0 (k : Fin 2) (H : Horn (NSS G) 0 k) :
    ∃ s : NerveSimplex G 1, ∀ i (hi : i ≠ k), (NSS G).face 0 i s = H.faceVal i hi := by
  let j0 : Fin 2 := ⟨1 - k.val, by omega⟩
  have hj0 : j0 ≠ k := by intro e; have := congrArg Fin.val e; simp [j0] at this; omega
  refine ⟨(NSS G).degen 0 ⟨0, by omega⟩ (H.faceVal j0 hj0), ?_⟩
  intro i hi
  have hij : i = j0 := by
    apply Fin.ext; have h1 : i.val ≠ k.val := fun e => hi (Fin.ext e)
    have := i.isLt; have := k.isLt; simp [j0]; omega
  subst hij
  by_cases h0 : (1 - k.val) = 0
  · have e : (⟨0, by omega⟩ : Fin 1).castSucc = j0 := Fin.ext (by simp only [Fin.val_castSucc, j0]; omega)
    have := (NSS G).face_degen_eq_left 0 ⟨0, by omega⟩ (H.faceVal j0 hj0)
    rw [e] at this; exact this
  · have e : (⟨0, by omega⟩ : Fin 1).succ = j0 := Fin.ext (by simp only [Fin.val_succ, j0]; omega)
    have := (NSS G).face_degen_eq_right 0 ⟨0, by omega⟩ (H.faceVal j0 hj0)
    rw [e] at this; exact this

lemma vert_face0 (y : NerveSimplex G 1) (i : Fin 2) :
    ((NSS G).face 0 i y).vert 0 = y.vert ⟨if i.val = 0 then 1 else 0, by split_ifs <;> omega⟩ := by
  show y.vert (cosimpFace 0 i 0) = _
  congr 1; apply Fin.ext; simp only [cf_val]; split_ifs <;> simp_all <;> omega

end Fill01b

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Fill1
variable (G : Groupoid)

lemma mk2_vert (v0 v1 v2 : G.Obj) (a b c : G.Arr) (ha hb hc hd he) (i : Fin 3) :
    (mk2 G v0 v1 v2 a b c ha hb hc hd he).vert i = if i.val = 0 then v0 else if i.val = 1 then v1 else v2 := rfl

lemma mk2_edge (v0 v1 v2 : G.Obj) (a b c : G.Arr) (ha hb hc hd he) (i j : Fin 3) (h) :
    (mk2 G v0 v1 v2 a b c ha hb hc hd he).edge i j h =
      if i.val = j.val then G.unit (if i.val = 0 then v0 else if i.val = 1 then v1 else v2)
      else if i.val = 0 ∧ j.val = 1 then a else if i.val = 1 then b else c := rfl

lemma face1_vert (s : NerveSimplex G 2) (r : Fin 3) (p : Fin 2) :
    ((NSS G).face 1 r s).vert p = s.vert (cosimpFace 1 r p) := rfl

lemma face1_edge (s : NerveSimplex G 2) (r : Fin 3) :
    ((NSS G).face 1 r s).edge 0 1 (by decide) =
      s.edge (cosimpFace 1 r 0) (cosimpFace 1 r 1) (by simp only [cf_val]; split_ifs <;> simp_all) := rfl

lemma fill1 (k : Fin 3) (H : Horn (NSS G) 1 k) :
    ∃ s : NerveSimplex G 2, ∀ i (hi : i ≠ k), (NSS G).face 1 i s = H.faceVal i hi := by
  obtain ⟨kv, hk⟩ := k
  interval_cases kv
  · -- k = 0 : faces 1 (0→2) and 2 (0→1)
    have h1 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, hk⟩ := by simp [Fin.ext_iff]
    have h2 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨0, hk⟩ := by simp [Fin.ext_iff]
    have C : (H.faceVal ⟨2, by omega⟩ h2).vert ⟨0, by omega⟩ = (H.faceVal ⟨1, by omega⟩ h1).vert ⟨0, by omega⟩ := by
      have := congrArg (fun s => NerveSimplex.vert s 0)
        (H.compat ⟨1, by omega⟩ ⟨1, by omega⟩ (le_refl _) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
      simp only [vert_face0] at this
      exact this
    let y1 := H.faceVal ⟨1, by omega⟩ h1
    let y2 := H.faceVal ⟨2, by omega⟩ h2
    let a := y2.edge 0 1 (by decide)
    let c := y1.edge 0 1 (by decide)
    have hsa : G.src a = y2.vert 0 := y2.src_edge _ _ _
    have hta : G.tgt a = y2.vert 1 := y2.tgt_edge _ _ _
    have hsc : G.src c = y1.vert 0 := y1.src_edge _ _ _
    have htc : G.tgt c = y1.vert 1 := y1.tgt_edge _ _ _
    have cond : G.src c = G.tgt (G.inv a) := by rw [G.tgt_inv, hsc, hsa]; exact C.symm
    let b := gc G c (G.inv a)
    have hsb : G.src b = y2.vert 1 := by rw [src_gc G cond, G.src_inv, hta]
    have htb : G.tgt b = y1.vert 1 := by rw [tgt_gc G cond, htc]
    have hcb : c = gc G b a := by
      rw [gc_assoc G cond (G.src_inv a), gc_inv_left, gc_unit_right G c _ (by rw [hsc, hsa]; exact C)]
    refine ⟨mk2 G (y2.vert 0) (y2.vert 1) (y1.vert 1) a b c hsa hta hsb htb hcb, ?_⟩
    intro i hi
    obtain ⟨iv, hiv⟩ := i
    interval_cases iv
    · exact absurd rfl hi
    · apply ns1_ext
      · rw [face1_vert, mk2_vert]; simp [cf_val]; exact C
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_edge, mk2_edge]; simp [cf_val]; rfl
    · apply ns1_ext
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_edge, mk2_edge]; simp [cf_val]; rfl
  · -- k = 1 : faces 0 (1→2) and 2 (0→1)
    have h0 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
    have h2 : (⟨2, by omega⟩ : Fin 3) ≠ ⟨1, hk⟩ := by simp [Fin.ext_iff]
    have C : (H.faceVal ⟨2, by omega⟩ h2).vert ⟨1, by omega⟩ = (H.faceVal ⟨0, by omega⟩ h0).vert ⟨0, by omega⟩ := by
      have := congrArg (fun s => NerveSimplex.vert s 0)
        (H.compat ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
      simp only [vert_face0] at this
      exact this
    let y0 := H.faceVal ⟨0, by omega⟩ h0
    let y2 := H.faceVal ⟨2, by omega⟩ h2
    let a := y2.edge 0 1 (by decide)
    let b := y0.edge 0 1 (by decide)
    have hsa : G.src a = y2.vert 0 := y2.src_edge _ _ _
    have hta : G.tgt a = y2.vert 1 := y2.tgt_edge _ _ _
    have hsb : G.src b = y2.vert 1 := (y0.src_edge _ _ _).trans C.symm
    have htb : G.tgt b = y0.vert 1 := y0.tgt_edge _ _ _
    refine ⟨mk2 G (y2.vert 0) (y2.vert 1) (y0.vert 1) a b (gc G b a) hsa hta hsb htb rfl, ?_⟩
    intro i hi
    obtain ⟨iv, hiv⟩ := i
    interval_cases iv
    · apply ns1_ext
      · rw [face1_vert, mk2_vert]; simp [cf_val]; exact C
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_edge, mk2_edge]; simp [cf_val]; rfl
    · exact absurd rfl hi
    · apply ns1_ext
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_edge, mk2_edge]; simp [cf_val]; rfl
  · -- k = 2 : faces 0 (1→2) and 1 (0→2)
    have h0 : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, hk⟩ := by simp [Fin.ext_iff]
    have h1 : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, hk⟩ := by simp [Fin.ext_iff]
    have C : (H.faceVal ⟨1, by omega⟩ h1).vert ⟨1, by omega⟩ = (H.faceVal ⟨0, by omega⟩ h0).vert ⟨1, by omega⟩ := by
      have := congrArg (fun s => NerveSimplex.vert s 0)
        (H.compat ⟨0, by omega⟩ ⟨0, by omega⟩ (le_refl _) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
      simp only [vert_face0] at this
      exact this
    let y0 := H.faceVal ⟨0, by omega⟩ h0
    let y1 := H.faceVal ⟨1, by omega⟩ h1
    let b := y0.edge 0 1 (by decide)
    let c := y1.edge 0 1 (by decide)
    have hsb : G.src b = y0.vert 0 := y0.src_edge _ _ _
    have htb : G.tgt b = y0.vert 1 := y0.tgt_edge _ _ _
    have hsc : G.src c = y1.vert 0 := y1.src_edge _ _ _
    have htc : G.tgt c = y1.vert 1 := y1.tgt_edge _ _ _
    have cond : G.src (G.inv b) = G.tgt c := by rw [G.src_inv, htb, htc]; exact C.symm
    let a := gc G (G.inv b) c
    have hsa : G.src a = y1.vert 0 := by rw [src_gc G cond, hsc]
    have hta : G.tgt a = y0.vert 0 := by rw [tgt_gc G cond, G.tgt_inv, hsb]
    have hcb : c = gc G b a := by
      rw [← gc_assoc G (G.tgt_inv b).symm cond, gc_inv_right, gc_unit_left G c _ (by rw [htb, htc]; exact C.symm)]
    refine ⟨mk2 G (y1.vert 0) (y0.vert 0) (y0.vert 1) a b c hsa hta hsb htb hcb, ?_⟩
    intro i hi
    obtain ⟨iv, hiv⟩ := i
    interval_cases iv
    · apply ns1_ext
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_edge, mk2_edge]; simp [cf_val]; rfl
    · apply ns1_ext
      · rw [face1_vert, mk2_vert]; simp [cf_val]; rfl
      · rw [face1_vert, mk2_vert]; simp [cf_val]; exact C.symm
      · rw [face1_edge, mk2_edge]; simp [cf_val]; rfl
    · exact absurd rfl hi

end Fill1

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section NG
variable (G : Groupoid)

lemma fillEx (n : ℕ) (k : Fin (n + 2)) (H : Horn (NSS G) n k) :
    ∃ s : (NSS G).obj (n + 1), ∀ i (hi : i ≠ k), (NSS G).face n i s = H.faceVal i hi := by
  rcases n with _ | _ | n
  · exact fill0 G k H
  · exact fill1 G k H
  · exact ⟨fillN G (n + 2) k H (by omega), fun i hi => fillN_spec G (n + 2) k H (by omega) i hi⟩

noncomputable def NG : KanComplex where
  toSimplicialSet := NSS G
  fill n k H := ⟨Classical.choose (fillEx G n k H), Classical.choose_spec (fillEx G n k H)⟩

def mk0 (m : G.Obj) : NerveSimplex G 0 where
  vert _ := m
  edge _ _ _ := G.unit m
  src_edge _ _ _ := G.src_unit m
  tgt_edge _ _ _ := G.tgt_unit m
  edge_refl _ := rfl
  edge_comp _ _ _ _ _ := by rw [← gc_eq]; exact gc_unit_left G _ _ (G.tgt_unit m).symm

lemma f1' (a : Fin (0 + 1)) : a = 0 := Fin.ext (by have := a.isLt; show a.val = 0; omega)

lemma mk0_eta (v : NerveSimplex G 0) : mk0 G (v.vert 0) = v := by
  apply ns_ext
  · intro i; rw [f1' i]; rfl
  · intro i j h
    have hi := f1' i; have hj := f1' j
    subst hi; subst hj
    show G.unit (v.vert 0) = v.edge 0 0 _
    rw [v.edge_refl]

noncomputable def mk1 (f : G.Arr) : NerveSimplex G 1 :=
  mk2 G (G.src f) (G.tgt f) (G.tgt f) f (G.unit (G.tgt f)) f rfl rfl (G.src_unit _) (G.tgt_unit _)
    (gc_unit_left G f _ rfl).symm |> nerveFace G 1 ⟨2, by omega⟩

lemma mk1_vert0 (f : G.Arr) : (mk1 G f).vert 0 = G.src f := rfl
lemma mk1_vert1 (f : G.Arr) : (mk1 G f).vert 1 = G.tgt f := rfl
lemma mk1_edge (f : G.Arr) : (mk1 G f).edge 0 1 (by decide) = f := rfl

lemma mk1_eta (e : NerveSimplex G 1) : mk1 G (e.edge 0 1 (by decide)) = e := by
  apply ns1_ext
  · rw [mk1_vert0]; exact e.src_edge _ _ _
  · rw [mk1_vert1]; exact e.tgt_edge _ _ _
  · rfl

lemma ns0_ext {s t : NerveSimplex G 0} (h : s.vert 0 = t.vert 0) : s = t := by
  rw [← mk0_eta G s, ← mk0_eta G t, h]

end NG

end OMA.X195w1_127844

namespace OMA.X195w1_127844

open OMA.S_mo_127844

section Part3
variable (G : Groupoid)

lemma face_mk1 (s : NerveSimplex G 1) (f : G.Arr) (h : s.edge 0 1 (by decide) = f) : s = mk1 G f :=
  (mk1_eta G s).symm.trans (congrArg (mk1 G) h)

lemma hom_eq (σ τ : KanBisection (NG G).toSimplicialSet)
    (h : BisHomotopic (NG G).toSimplicialSet σ τ) : σ.sectionMap = τ.sectionMap := by
  funext x
  obtain ⟨α, h2, h1, h0⟩ := h x
  have E2 := congrArg (fun s : NerveSimplex G 1 => s.edge 0 1 (by decide)) h2
  have E1 := congrArg (fun s : NerveSimplex G 1 => s.edge 0 1 (by decide)) h1
  have E0 := congrArg (fun s : NerveSimplex G 1 => s.edge 0 1 (by decide)) h0
  change α.edge _ _ _ = x.edge _ _ _ at E2
  change α.edge _ _ _ = (σ.sectionMap x).edge 0 1 _ at E1
  change α.edge _ _ _ = (τ.sectionMap x).edge 0 1 _ at E0
  rw [edge_congr G x (show cosimpDegen 0 ⟨0, by omega⟩ 0 = 0 by decide)
    (show cosimpDegen 0 ⟨0, by omega⟩ 1 = 0 by decide) _ (le_refl _), x.edge_refl] at E2
  have hc := ns_comp G α ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp)
  rw [edge_congr G α (show (⟨1, by omega⟩ : Fin 3) = cosimpFace 1 ⟨0, by omega⟩ 0 by decide)
    (show (⟨2, by omega⟩ : Fin 3) = cosimpFace 1 ⟨0, by omega⟩ 1 by decide) _ (by decide), E0,
    edge_congr G α (show (⟨0, by omega⟩ : Fin 3) = cosimpFace 1 ⟨2, by omega⟩ 0 by decide)
    (show (⟨1, by omega⟩ : Fin 3) = cosimpFace 1 ⟨2, by omega⟩ 1 by decide) _ (by decide), E2,
    edge_congr G α (show (⟨0, by omega⟩ : Fin 3) = cosimpFace 1 ⟨1, by omega⟩ 0 by decide)
    (show (⟨2, by omega⟩ : Fin 3) = cosimpFace 1 ⟨1, by omega⟩ 1 by decide) _ (by decide), E1] at hc
  have hs : x.vert 0 = G.src ((τ.sectionMap x).edge 0 1 (by decide)) := by
    have A : (τ.sectionMap x).vert 0 = x.vert 0 :=
      congrArg (fun s : NerveSimplex G 0 => s.vert 0) (τ.src_eq x)
    exact A.symm.trans (NerveSimplex.src_edge (G := G) (τ.sectionMap x) 0 1 (by decide)).symm
  rw [gc_unit_right G _ _ hs] at hc
  rw [← mk1_eta G (σ.sectionMap x), ← mk1_eta G (τ.sectionMap x), hc]

lemma bh_of_eq (σ τ : KanBisection (NG G).toSimplicialSet) (h : σ.sectionMap = τ.sectionMap) :
    BisHomotopic (NG G).toSimplicialSet σ τ := by
  intro x
  obtain ⟨α, h1, h2, h3⟩ := bh_refl (NG G) σ x
  exact ⟨α, h1, h2, h3.trans (congrFun h x)⟩

def kbB (b : GroupoidBisection G) : Bijection (NerveSimplex G 0) (NerveSimplex G 0) where
  toFun v := mk0 G (b.tgtBijection.toFun (v.vert 0))
  invFun v := mk0 G (b.tgtBijection.invFun (v.vert 0))
  left_inv v := ns0_ext G (b.tgtBijection.left_inv (v.vert 0))
  right_inv v := ns0_ext G (b.tgtBijection.right_inv (v.vert 0))

noncomputable def kb (b : GroupoidBisection G) : KanBisection (NG G).toSimplicialSet where
  sectionMap v := mk1 G (b.sectionMap (v.vert 0))
  src_eq v := ns0_ext G (b.src_eq (v.vert 0))
  tgtBijection := kbB G b
  tgt_eq v := ns0_ext G (b.tgt_eq (v.vert 0))

noncomputable def gbB (σ : KanBisection (NG G).toSimplicialSet) : Bijection G.Obj G.Obj where
  toFun m := (σ.tgtBijection.toFun (mk0 G m)).vert 0
  invFun m := (σ.tgtBijection.invFun (mk0 G m)).vert 0
  left_inv m := by
    show (σ.tgtBijection.invFun (mk0 G ((σ.tgtBijection.toFun (mk0 G m)).vert 0))).vert 0 = m
    have e := mk0_eta G (σ.tgtBijection.toFun (mk0 G m))
    rw [e]
    exact congrArg (fun s : NerveSimplex G 0 => s.vert 0) (σ.tgtBijection.left_inv (mk0 G m))
  right_inv m := by
    show (σ.tgtBijection.toFun (mk0 G ((σ.tgtBijection.invFun (mk0 G m)).vert 0))).vert 0 = m
    have e := mk0_eta G (σ.tgtBijection.invFun (mk0 G m))
    rw [e]
    exact congrArg (fun s : NerveSimplex G 0 => s.vert 0) (σ.tgtBijection.right_inv (mk0 G m))

noncomputable def gb (σ : KanBisection (NG G).toSimplicialSet) : GroupoidBisection G where
  sectionMap m := (σ.sectionMap (mk0 G m)).edge 0 1 (by decide)
  src_eq m := (NerveSimplex.src_edge (G := G) (σ.sectionMap (mk0 G m)) 0 1 (by decide)).trans
    (congrArg (fun s : NerveSimplex G 0 => s.vert 0) (σ.src_eq (mk0 G m)))
  tgtBijection := gbB G σ
  tgt_eq m := (NerveSimplex.tgt_edge (G := G) (σ.sectionMap (mk0 G m)) 0 1 (by decide)).trans
    (congrArg (fun s : NerveSimplex G 0 => s.vert 0) (σ.tgt_eq (mk0 G m)))

lemma ic_kb (b1 b2 : GroupoidBisection G) :
    IsComposite (NG G).toSimplicialSet (kb G b1) (kb G b2) (kb G ((GGs G).mul b1 b2)) := by
  intro v
  let m := v.vert 0
  let a := b2.sectionMap m
  let b := b1.sectionMap (b2.tgtBijection.toFun m)
  have hab : G.src b = G.tgt a := (b1.src_eq _).trans (b2.tgt_eq m).symm
  refine ⟨mk2 G (G.src a) (G.tgt a) (G.tgt b) a b (gc G b a) rfl rfl hab rfl rfl, ?_, ?_, ?_⟩
  · exact face_mk1 G _ _ (by refine (face1_edge G _ _).trans ?_; rw [mk2_edge]; simp [cf_val]; rfl)
  · exact face_mk1 G _ _ (by refine (face1_edge G _ _).trans ?_; rw [mk2_edge]; simp [cf_val]; rfl)
  · refine face_mk1 G _ _ ?_
    refine (face1_edge G _ _).trans ?_
    rw [mk2_edge]; simp [cf_val]
    exact gc_eq G hab

lemma kb_one : (kb G (groupoidBisOne G)).sectionMap = (kanBisOne (NG G).toSimplicialSet).sectionMap := by
  funext v
  symm
  apply face_mk1
  change v.edge _ _ _ = G.unit (v.vert 0)
  rw [edge_congr G v (show cosimpDegen 0 ⟨0, by omega⟩ 0 = 0 by decide)
    (show cosimpDegen 0 ⟨0, by omega⟩ 1 = 0 by decide) _ (le_refl _), v.edge_refl]

noncomputable def toH : GroupHom (GGs G) (GXs (NG G)) where
  toFun b := Quot.mk _ (kb G b)
  map_mul b1 b2 := (mul_mk (NG G) _ _ _ (ic_kb G b1 b2)).symm
  map_one := Quot.sound (bh_of_eq G _ _ (kb_one G))

lemma gb_resp (σ τ : KanBisection (NG G).toSimplicialSet) (h : BisHomotopic (NG G).toSimplicialSet σ τ) :
    gb G σ = gb G τ := by
  apply gb_ext; intro m
  show (σ.sectionMap (mk0 G m)).edge 0 1 _ = (τ.sectionMap (mk0 G m)).edge 0 1 _
  rw [hom_eq G σ τ h]

noncomputable def psiF : BisGroup (NG G) → GroupoidBisection G := Quot.lift (gb G) (gb_resp G)

lemma LI (b : GroupoidBisection G) : psiF G ((toH G).toFun b) = b := by
  apply gb_ext; intro m; rfl

lemma RI (q : BisGroup (NG G)) : (toH G).toFun (psiF G q) = q := by
  induction q using Quot.ind with | mk σ => ?_
  apply Quot.sound
  apply bh_of_eq
  funext v
  show mk1 G ((σ.sectionMap (mk0 G (v.vert 0))).edge 0 1 _) = σ.sectionMap v
  have e1 := mk1_eta G (σ.sectionMap (mk0 G (v.vert 0)))
  have e2 : mk0 G (v.vert 0) = v := mk0_eta G v
  rw [e1, e2]

noncomputable def psiH : GroupHom (GXs (NG G)) (GGs G) where
  toFun := psiF G
  map_mul x y := by
    calc psiF G ((GXs (NG G)).mul x y)
        = psiF G ((GXs (NG G)).mul ((toH G).toFun (psiF G x)) ((toH G).toFun (psiF G y))) := by
          rw [RI, RI]
      _ = psiF G ((toH G).toFun ((GGs G).mul (psiF G x) (psiF G y))) := by rw [(toH G).map_mul]
      _ = (GGs G).mul (psiF G x) (psiF G y) := LI G _
  map_one := by
    calc psiF G (GXs (NG G)).one = psiF G ((toH G).toFun (GGs G).one) := by rw [(toH G).map_one]
      _ = (GGs G).one := LI G _

lemma part3 : ∃ (NG : KanComplex) (GG : GroupStruct (GroupoidBisection G))
        (GNG : GroupStruct (BisGroup NG)),
      IsGroupoidNerve G NG.toSimplicialSet ∧
      GG.mul = groupoidBisMul G ∧
      GG.one = groupoidBisOne G ∧
      GG.inv = groupoidBisInv G ∧
      (∀ σ τ : KanBisection NG.toSimplicialSet,
        BisHomotopic NG.toSimplicialSet σ τ ↔ σ.sectionMap = τ.sectionMap) ∧
      (∀ σ₁ σ₂ τ : KanBisection NG.toSimplicialSet,
        IsComposite NG.toSimplicialSet σ₁ σ₂ τ →
        GNG.mul (Quot.mk _ σ₁) (Quot.mk _ σ₂) = Quot.mk _ τ) ∧
      Nonempty (GroupIso GG GNG) :=
  ⟨NG G, GGs G, GXs (NG G), ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl,
    fun σ τ => ⟨hom_eq G σ τ, bh_of_eq G σ τ⟩, mul_mk (NG G),
    ⟨⟨toH G, psiH G, LI G, RI G⟩⟩⟩

end Part3

end OMA.X195w1_127844

theorem OMA.solution : type_of% @OMA.S_mo_127844.main :=
  ⟨fun G => ⟨OMA.X195w1_127844.GGs G, rfl, rfl, rfl⟩, fun X => OMA.X195w1_127844.part2 X,
    fun G => OMA.X195w1_127844.part3 G, OMA.X195w1_127844.part4⟩
