import OMAStatements.S_mo_389628

open OMA.S_mo_389628

namespace OMA.P_mo_389628
open CategoryTheory
universe u v w

theorem build {X : Type w} (M : Two.{u,v,w} X) (hL : Laws M) {C D : Type w} (i : C → X) (j : D → X)
    (L : C → D) (R : D → C) (a : ∀ c, M.H (i c) (j (L c))) (b : ∀ d, M.H (i (R d)) (j d))
    (pI : ∀ c d, M.H (i c) (j d) ⥤ M.H (j (L c)) (j d))
    (pI1 : ∀ c d, pre M (z := j d) (a c) ⋙ pI c d = 𝟭 _)
    (pI2 : ∀ c d, pI c d ⋙ pre M (z := j d) (a c) = 𝟭 _)
    (qI : ∀ c d, M.H (i c) (j d) ⥤ M.H (i c) (i (R d)))
    (qI1 : ∀ c d, post M (x := i c) (b d) ⋙ qI c d = 𝟭 _)
    (qI2 : ∀ c d, qI c d ⋙ post M (x := i c) (b d) = 𝟭 _)
    (eI : ∀ c d, M.H (j (L c)) (j d) ≅ M.H (i c) (i (R d)))
    (eh : ∀ c d, (eI c d).hom.toFunctor = pre M (z := j d) (a c) ⋙ qI c d) :
    Nonempty (Adj M i j L R) := by
  have pc : ∀ {P : Cat.{v,u}} c d (u : P ⥤ M.H (j (L c)) (j d)) (v : P ⥤ M.H (i c) (j d)),
      m M (K (a c)) u = v → u = v ⋙ pI c d := by
    intro P c d u v h
    rw [← h]
    show u = (u ⋙ pre M (z := j d) (a c)) ⋙ pI c d
    rw [Functor.assoc, pI1, Functor.comp_id]
  have pr : ∀ {P : Cat.{v,u}} c d (v : P ⥤ M.H (i c) (j d)), m M (K (a c)) (v ⋙ pI c d) = v := by
    intro P c d v
    show (v ⋙ pI c d) ⋙ pre M (z := j d) (a c) = v
    rw [Functor.assoc, pI2, Functor.comp_id]
  have qc : ∀ {P : Cat.{v,u}} c d (w : P ⥤ M.H (i c) (i (R d))) (v : P ⥤ M.H (i c) (j d)),
      m M w (K (b d)) = v → w = v ⋙ qI c d := by
    intro P c d w v h
    rw [← h]
    show w = (w ⋙ post M (x := i c) (b d)) ⋙ qI c d
    rw [Functor.assoc, qI1, Functor.comp_id]
  have qr : ∀ {P : Cat.{v,u}} c d (v : P ⥤ M.H (i c) (j d)), m M (v ⋙ qI c d) (K (b d)) = v := by
    intro P c d v
    show (v ⋙ qI c d) ⋙ post M (x := i c) (b d) = v
    rw [Functor.assoc, qI2, Functor.comp_id]
  have qlin : ∀ {P : Cat.{v,u}} c c' d (f : P ⥤ M.H (i c) (i c')) (v : P ⥤ M.H (i c') (j d)),
      m M f (v ⋙ qI c' d) = m M f v ⋙ qI c d := by
    intro P c c' d f v
    apply qc c d _ (m M f v)
    rw [hL.assoc, qr]
  let Fm : ∀ c1 c2, M.H (i c1) (i c2) ⥤ M.H (j (L c1)) (j (L c2)) :=
    fun c1 c2 => post M (x := i c1) (a c2) ⋙ pI c1 (L c2)
  let Gm : ∀ d1 d2, M.H (j d1) (j d2) ⥤ M.H (i (R d1)) (i (R d2)) :=
    fun d1 d2 => pre M (z := j d2) (b d1) ⋙ qI (R d1) d2
  have hF : ∀ {P : Cat.{v,u}} c1 c2 (f : P ⥤ M.H (i c1) (i c2)),
      m M (K (a c1)) (f ⋙ Fm c1 c2) = m M f (K (a c2)) :=
    fun c1 c2 f => pr c1 (L c2) (m M f (K (a c2)))
  have hG : ∀ {P : Cat.{v,u}} d1 d2 (g : P ⥤ M.H (j d1) (j d2)),
      m M (g ⋙ Gm d1 d2) (K (b d2)) = m M (K (b d1)) g :=
    fun d1 d2 g => qr (R d1) d2 (m M (K (b d1)) g)
  have Fids : ∀ (P : Cat.{v,u}) c, K (M.id (i c)) ⋙ Fm c c = (K (M.id (j (L c))) : P ⥤ _) := by
    intro P c
    symm
    apply pc c (L c) _ (K (M.id (i c)) ⋙ post M (x := i c) (a c))
    exact (hL.r _).trans (hL.l _).symm
  have Fcmp : ∀ {P : Cat.{v,u}} {c1 c2 c3} (f : P ⥤ M.H (i c1) (i c2)) (g : P ⥤ M.H (i c2) (i c3)),
      m M f g ⋙ Fm c1 c3 = m M (f ⋙ Fm c1 c2) (g ⋙ Fm c2 c3) := by
    intro P c1 c2 c3 f g
    symm
    apply pc c1 (L c3) _ (m M f g ⋙ post M (x := i c1) (a c3))
    rw [← hL.assoc, hF, hL.assoc, hF, ← hL.assoc]
    rfl
  have Gids : ∀ (P : Cat.{v,u}) d, K (M.id (j d)) ⋙ Gm d d = (K (M.id (i (R d))) : P ⥤ _) := by
    intro P d
    symm
    apply qc (R d) d _ (K (M.id (j d)) ⋙ pre M (z := j d) (b d))
    exact (hL.l _).trans (hL.r _).symm
  have Gcmp : ∀ {P : Cat.{v,u}} {d1 d2 d3} (f : P ⥤ M.H (j d1) (j d2)) (g : P ⥤ M.H (j d2) (j d3)),
      m M f g ⋙ Gm d1 d3 = m M (f ⋙ Gm d1 d2) (g ⋙ Gm d2 d3) := by
    intro P d1 d2 d3 f g
    symm
    apply qc (R d1) d3 _ (m M f g ⋙ pre M (z := j d3) (b d1))
    rw [hL.assoc, hG, ← hL.assoc, hG, hL.assoc]
    rfl
  have left : ∀ {P : Cat.{v,u}} {c1 c2 d} (f : P ⥤ M.H (i c1) (i c2)) (h : P ⥤ M.H (j (L c2)) (j d)),
      m M (f ⋙ Fm c1 c2) h ⋙ (eI c1 d).hom.toFunctor = m M f (h ⋙ (eI c2 d).hom.toFunctor) := by
    intro P c1 c2 d f h
    rw [eh, eh]
    show (m M (f ⋙ Fm c1 c2) h ⋙ pre M (z := j d) (a c1)) ⋙ qI c1 d
      = m M f ((h ⋙ pre M (z := j d) (a c2)) ⋙ qI c2 d)
    rw [qlin]
    congr 1
    show m M (K (a c1)) (m M (f ⋙ Fm c1 c2) h) = m M f (m M (K (a c2)) h)
    rw [← hL.assoc, hF, hL.assoc]
  have right : ∀ {P : Cat.{v,u}} {c d e'} (h : P ⥤ M.H (j (L c)) (j d)) (g : P ⥤ M.H (j d) (j e')),
      m M h g ⋙ (eI c e').hom.toFunctor = m M (h ⋙ (eI c d).hom.toFunctor) (g ⋙ Gm d e') := by
    intro P c d e' h g
    rw [eh, eh]
    symm
    apply qc c e' _ (m M h g ⋙ pre M (z := j e') (a c))
    rw [hL.assoc, hG, ← hL.assoc]
    have h1 : m M (h ⋙ (pre M (z := j d) (a c) ⋙ qI c d)) (K (b d)) = h ⋙ pre M (z := j d) (a c) :=
      qr c d (h ⋙ pre M (z := j d) (a c))
    rw [h1]
    show m M (m M (K (a c)) h) g = m M (K (a c)) (m M h g)
    exact hL.assoc _ _ _
  exact ⟨⟨⟨Fm, Fids, Fcmp⟩, ⟨Gm, Gids, Gcmp⟩, eI, left, right⟩⟩

end OMA.P_mo_389628

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_389628.main := by
  intro X M q hL _hE C D L R a b hpre hpost
  exact OMA.P_mo_389628.build M hL Subtype.val Subtype.val L R a b
    (fun c d => haveI := hpre c d; (inv (pre M (z := d.val) (a c)).toCatHom).toFunctor)
    (fun c d => haveI := hpre c d; congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id (pre M (z := d.val) (a c)).toCatHom))
    (fun c d => haveI := hpre c d; congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id (pre M (z := d.val) (a c)).toCatHom))
    (fun c d => haveI := hpost c d; (inv (post M (x := c.val) (b d)).toCatHom).toFunctor)
    (fun c d => haveI := hpost c d; congrArg Cat.Hom.toFunctor (IsIso.hom_inv_id (post M (x := c.val) (b d)).toCatHom))
    (fun c d => haveI := hpost c d; congrArg Cat.Hom.toFunctor (IsIso.inv_hom_id (post M (x := c.val) (b d)).toCatHom))
    (fun c d => @asIso _ _ _ _ (pre M (z := d.val) (a c)).toCatHom (hpre c d) ≪≫
      (@asIso _ _ _ _ (post M (x := c.val) (b d)).toCatHom (hpost c d)).symm)
    (fun c d => rfl)
