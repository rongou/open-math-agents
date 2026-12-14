import OMAStatements.S_mo_440197

open OMA.S_mo_440197

namespace OMA.P_mo_440197

def idHom (A : Grp) : GrpHom A A :=
  ⟨id, fun _ _ => rfl, rfl⟩

def compHom {A B C : Grp} (g : GrpHom B C) (f : GrpHom A B) : GrpHom A C where
  toFun x := g.toFun (f.toFun x)
  map_mul x y := by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]

lemma isoBij {A B : Grp} (f : GrpIso A B) : Function.Bijective f.toHom.toFun :=
  ⟨fun x y h => (f.left_inv x).symm.trans ((congrArg f.invHom.toFun h).trans (f.left_inv y)),
   fun y => ⟨f.invHom.toFun y, f.right_inv y⟩⟩

noncomputable def makeIso {A B : Grp} (f : GrpHom A B) (hf : Function.Bijective f.toFun) :
    GrpIso A B := by
  let g : B.G → A.G := fun y => Classical.choose (hf.2 y)
  have hg (y : B.G) : f.toFun (g y) = y := Classical.choose_spec (hf.2 y)
  exact ⟨f, ⟨g, fun x y => hf.1 (by rw [hg, f.map_mul, hg, hg]),
    hf.1 (by rw [hg, f.map_one])⟩, fun x => hf.1 (hg _), hg⟩

lemma push {K A B P : Grp} (f : GrpHom K A) (g : GrpIso K B)
    (i : GrpHom A P) (j : GrpHom B P) (h : IsGrpPushout f g.toHom i j) :
    Function.Bijective i.toFun := by
  obtain ⟨u, hu, hv, _⟩ := h.2 A (idHom A) (compHom f g.invHom) (by
    intro k
    change f.toFun k = f.toFun (g.invHom.toFun (g.toHom.toFun k))
    rw [g.left_inv])
  obtain ⟨v, _, _, uniq⟩ := h.2 P i j h.1
  have hid := uniq (idHom P) (fun _ => rfl) (fun _ => rfl)
  have hcomp := uniq (compHom i u) (by
    intro x
    change i.toFun (u.toFun (i.toFun x)) = i.toFun x
    rw [hu]
    rfl) (by
    intro y
    change i.toFun (u.toFun (j.toFun y)) = j.toFun y
    rw [hv]
    change i.toFun (f.toFun (g.invHom.toFun y)) = j.toFun y
    rw [h.1, g.right_inv])
  exact ⟨fun x y e => by
    have he := congrArg u.toFun e
    simpa only [hu, idHom, id] using he,
    fun p => ⟨u.toFun p, (hcomp p).trans (hid p).symm⟩⟩

lemma homInv {A B : Grp} (f : GrpHom A B) (x : A.G) :
    f.toFun (A.inv x) = B.inv (f.toFun x) := by
  have h : B.mul (f.toFun (A.inv x)) (f.toFun x) = B.one := by
    rw [← f.map_mul, A.inv_mul, f.map_one]
  calc
    _ = B.mul (f.toFun (A.inv x)) B.one := (B.mul_one _).symm
    _ = B.mul (f.toFun (A.inv x)) (B.mul (f.toFun x) (B.inv (f.toFun x))) := by rw [B.mul_inv]
    _ = B.mul (B.mul (f.toFun (A.inv x)) (f.toFun x)) (B.inv (f.toFun x)) :=
      (B.mul_assoc _ _ _).symm
    _ = _ := by rw [h, B.one_mul]

lemma projBij (L : FiberBundleLES) (hc : ∀ a, L.incl.toFun a = L.pi1E.one) :
    Function.Bijective L.proj.toFun := by
  refine ⟨?_, fun b => ⟨L.proj_lift b, L.proj_lift_spec b⟩⟩
  intro x y hxy
  have h : L.proj.toFun (L.pi1E.mul (L.pi1E.inv x) y) = L.pi1B.one := by
    rw [L.proj.map_mul, homInv, hxy, L.pi1B.inv_mul]
  obtain ⟨a, ha⟩ := (L.exact_E _).mp h
  have he := ha.symm.trans (hc a)
  calc
    x = L.pi1E.mul x L.pi1E.one := (L.pi1E.mul_one _).symm
    _ = L.pi1E.mul x (L.pi1E.mul (L.pi1E.inv x) y) := by rw [he]
    _ = y := by rw [← L.pi1E.mul_assoc, L.pi1E.mul_inv, L.pi1E.one_mul]

lemma trivialProj (L : FiberBundleLES) (h : IsTrivialGrp L.pi1F) :
    Function.Bijective L.proj.toFun :=
  projBij L (fun a => (congrArg L.incl.toFun (h a)).trans L.incl.map_one)

lemma castBij {A B C D : Grp} (hA : A = C) (hB : B = D)
    (f : GrpHom A B) (g : GrpHom C D)
    (h : ∀ x : C.G, g.toFun x = hB ▸ f.toFun (hA.symm ▸ x))
    (hf : Function.Bijective f.toFun) : Function.Bijective g.toFun := by
  subst C
  subst D
  have he : g.toFun = f.toFun := funext h
  rw [he]
  exact hf

def hopf : FiberBundleLES where
  pi2B := intGrp
  pi1F := intGrp
  pi1E := unitGrp
  pi1B := unitGrp
  boundary := idHom intGrp
  incl := ⟨fun _ => (), fun _ _ => rfl, rfl⟩
  proj := idHom unitGrp
  exact_F a := ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  exact_E e := ⟨fun _ => ⟨intGrp.one, by cases e; rfl⟩, fun _ => by cases e; rfl⟩
  proj_lift b := b
  proj_lift_spec _ := rfl

end OMA.P_mo_440197

open OMA.P_mo_440197

theorem OMA.solution : type_of% @OMA.S_mo_440197.main := by
  refine ⟨fun f g i j h => push f g i j h, ?_, ?_, ?_⟩
  · intro L
    exact ⟨trivialProj L, fun hs => projBij L (fun a => (L.exact_F a).mpr (hs a))⟩
  · intro D
    have hS := castBij D.sphere_E D.sphere_B D.sphereBundle.proj D.pS D.pS_eq
      (trivialProj D.sphereBundle D.sphere_fiber_trivial)
    have hE := castBij D.proj_E D.proj_B D.projBundle.proj D.pE D.pE_eq
      (trivialProj D.projBundle D.proj_fiber_trivial)
    have hQ : Function.Bijective D.qE.toFun := by
      refine ⟨?_, ?_⟩
      · intro x y h
        exact hS.1 ((D.bundle_comm x).symm.trans
          ((congrArg D.pE.toFun h).trans (D.bundle_comm y)))
      · intro y
        obtain ⟨x, hx⟩ := hS.2 (D.pE.toFun y)
        exact ⟨x, hE.1 ((D.bundle_comm x).trans hx)⟩
    have hU := push D.fM (makeIso D.pS hS) D.iU D.iC D.svk_M
    have hU' := push D.fM' (makeIso D.qE hQ) D.iU' D.iE D.svk_M'
    have hStar : Function.Bijective D.piStar.toFun := by
      constructor
      · intro x y h
        obtain ⟨a, rfl⟩ := hU'.2 x
        obtain ⟨b, rfl⟩ := hU'.2 y
        apply congrArg D.iU'.toFun
        apply (isoBij D.psi).1
        apply hU.1
        simpa only [D.blowup_comm] using h
      · intro x
        obtain ⟨u, rfl⟩ := hU.2 x
        exact ⟨D.iU'.toFun (D.psi.invHom.toFun u), by rw [D.blowup_comm, D.psi.right_inv]⟩
    exact ⟨hS, hE, hQ, hU, hU', hStar, fun h x => hStar.1 ((h _).trans D.piStar.map_one.symm),
      fun h x => by obtain ⟨y, rfl⟩ := hStar.2 x; rw [h y, D.piStar.map_one]⟩
  · refine ⟨⟨hopf, rfl, rfl, rfl, rfl, ?_, isoBij ⟨idHom unitGrp, idHom unitGrp, fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
    · intro h
      have he : (1 : Int) = 0 := h (1 : Int)
      exact (by decide : (1 : Int) ≠ 0) he
    · refine ⟨?_, ⟨?_⟩⟩
      · intro h
        have he : true = false := h true
        cases he
      · intro i
        have he : (i.toHom.toFun true : Unit) = i.toHom.toFun false := @Subsingleton.elim Unit inferInstance _ _
        have hf : true = false := (isoBij i).1 he
        cases hf
