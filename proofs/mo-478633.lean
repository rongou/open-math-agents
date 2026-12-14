import OMAStatements.S_mo_478633
import Mathlib

open OMA.S_mo_478633
namespace OMA.P_mo_478633

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

@[simp] theorem dual_add (f g : AlgDual k A) (a : A) :
    (f + g).toLinearMap a = f.toLinearMap a + g.toLinearMap a := rfl
@[simp] theorem dual_sub (f g : AlgDual k A) (a : A) :
    (f - g).toLinearMap a = f.toLinearMap a - g.toLinearMap a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; rfl
@[simp] theorem dual_zero (a : A) : (0 : AlgDual k A).toLinearMap a = 0 := rfl
@[simp] theorem dual_act (a b : A) (f : AlgDual k A) :
    (a • f).toLinearMap b = f.toLinearMap (a*b) := rfl
@[simp] theorem dual_scale (c : k) (f : AlgDual k A) (b : A) :
    (c • f).toLinearMap b = c * f.toLinearMap b := rfl

theorem dual_ext {f g : AlgDual k A} (h : ∀ a, f.toLinearMap a = g.toLinearMap a) : f = g := by
  cases f; cases g
  congr 1
  exact LinearMap.ext h

theorem dual_inj : IsInjectiveMod A (AlgDual k A) := by
  intro N₁ N₂ _ _ _ _ i hi f
  letI : Module k N₁ := Module.compHom N₁ (algebraMap k A)
  letI : Module k N₂ := Module.compHom N₂ (algebraMap k A)
  let j : N₁ →ₗ[k] N₂ :=
    { toFun := i, map_add' := i.map_add, map_smul' := fun c x => i.map_smul (algebraMap k A c) x }
  obtain ⟨r, hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let l : N₂ →ₗ[k] k :=
    { toFun := fun x => (f (r x)).toLinearMap 1
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        change (f (r (c • x))).toLinearMap 1 = c * (f (r x)).toLinearMap 1
        rw [map_smul]
        change (f ((algebraMap k A c) • r x)).toLinearMap 1 = _
        rw [map_smul]
        rw [dual_act, ← Algebra.smul_def, map_smul, smul_eq_mul] }
  let g : N₂ →ₗ[A] AlgDual k A :=
    { toFun := fun x =>
        ⟨{ toFun := fun a => l (a • x)
           map_add' := by intro a b; rw [add_smul, map_add]
           map_smul' := by
             intro c a
             change l ((c • a) • x) = c * l (a • x)
             rw [Algebra.smul_def, mul_smul]
             exact l.map_smul c (a • x) }⟩
      map_add' := by
        intro x y
        apply dual_ext
        intro a
        change l (a • (x+y)) = l (a • x) + l (a • y)
        rw [smul_add, map_add]
      map_smul' := by
        intro a x
        apply dual_ext
        intro b
        change l (b • a • x) = l ((a*b) • x)
        rw [smul_smul, mul_comm] }
  refine ⟨g, ?_⟩
  apply LinearMap.ext
  intro x
  apply dual_ext
  intro a
  change (f (r (a • i x))).toLinearMap 1 = (f x).toLinearMap a
  rw [← i.map_smul]
  have h : r (i (a • x)) = a • x := DFunLike.congr_fun hr (a • x)
  rw [h, map_smul, dual_act, mul_one]

theorem ext_vanish (A X I : Type) [CommRing A] [AddCommGroup X] [Module A X]
    [AddCommGroup I] [Module A I] (P : ProjResolution A X) (hI : IsInjectiveMod A I)
    (n : ℕ) (c : ExtCohomology P I n) : c = extZero P I n := by
  let _ := P.instAdd n
  let _ := P.instMod n
  let _ := P.instAdd (n+1)
  let _ := P.instMod (n+1)
  let _ := P.instAdd (n+2)
  let _ := P.instMod (n+2)
  induction c using Quot.inductionOn with
  | _ f =>
    let d := P.d n
    have hk : LinearMap.ker d ≤ LinearMap.ker f.val := by
      intro x hx
      obtain ⟨y, rfl⟩ := (P.exact_succ n x).mp hx
      exact f.property y
    let g := ((LinearMap.ker d).liftQ f.val hk).comp d.quotKerEquivRange.symm.toLinearMap
    obtain ⟨h, hh⟩ := hI _ _ (LinearMap.range d).subtype Subtype.val_injective g
    apply Quot.sound
    refine ⟨h, fun x => ?_⟩
    change f.val x - 0 = h (d x)
    rw [sub_zero]
    have he := DFunLike.congr_fun hh (d.rangeRestrict x)
    change h (d x) = g (d.rangeRestrict x) at he
    rw [he]
    change f.val x = (LinearMap.ker d).liftQ f.val hk (d.quotKerEquivRange.symm (d.rangeRestrict x))
    rw [show d.rangeRestrict x = d.quotKerEquivRange ((LinearMap.ker d).mkQ x) from rfl,
      LinearEquiv.symm_apply_apply]
    rfl

@[simp] theorem D_add0 (a b : DualNumbers k) : (a+b).c0 = a.c0+b.c0 := rfl
@[simp] theorem D_smul0 (s : k) (a : DualNumbers k) : (s • a).c0 = s*a.c0 := rfl
@[simp] theorem D_add1 (a b : DualNumbers k) : (a+b).c1 = a.c1+b.c1 := rfl
@[simp] theorem D_smul1 (s : k) (a : DualNumbers k) : (s • a).c1 = s*a.c1 := rfl
@[simp] theorem D_mul0 (a b : DualNumbers k) : (a*b).c0 = a.c0*b.c0 := rfl
@[simp] theorem D_mul1 (a b : DualNumbers k) : (a*b).c1 = a.c0*b.c1+a.c1*b.c0 := rfl

def witness2 : DualNumbers k →ₗ[k] DualNumbers k →ₗ[k] AlgDual k (DualNumbers k) :=
  { toFun := fun a =>
      { toFun := fun b =>
          ⟨{ toFun := fun d => a.c1*b.c1*d.c1
             map_add' := by intros; simp; ring
             map_smul' := by intros; simp [smul_eq_mul]; ring }⟩
        map_add' := by
          intro x y
          apply dual_ext
          intro d
          change a.c1*(x+y).c1*d.c1 = a.c1*x.c1*d.c1 + a.c1*y.c1*d.c1
          simp; ring
        map_smul' := by
          intro s x
          apply dual_ext
          intro d
          change a.c1*(s • x).c1*d.c1 = s * (a.c1*x.c1*d.c1)
          simp; ring }
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro b
      apply dual_ext
      intro d
      change (x+y).c1*b.c1*d.c1 = x.c1*b.c1*d.c1 + y.c1*b.c1*d.c1
      simp; ring
    map_smul' := by
      intro s x
      apply LinearMap.ext
      intro b
      apply dual_ext
      intro d
      change (s • x).c1*b.c1*d.c1 = s * (x.c1*b.c1*d.c1)
      simp; ring }

@[simp] theorem T_add0 (a b : TruncTwoVar k) : (a+b).c0 = a.c0+b.c0 := rfl
@[simp] theorem T_smul0 (s : k) (a : TruncTwoVar k) : (s • a).c0 = s*a.c0 := rfl
@[simp] theorem T_add1 (a b : TruncTwoVar k) : (a+b).c1 = a.c1+b.c1 := rfl
@[simp] theorem T_smul1 (s : k) (a : TruncTwoVar k) : (s • a).c1 = s*a.c1 := rfl
@[simp] theorem T_add2 (a b : TruncTwoVar k) : (a+b).c2 = a.c2+b.c2 := rfl
@[simp] theorem T_smul2 (s : k) (a : TruncTwoVar k) : (s • a).c2 = s*a.c2 := rfl
@[simp] theorem T_mul0 (a b : TruncTwoVar k) : (a*b).c0 = a.c0*b.c0 := rfl
@[simp] theorem T_mul1 (a b : TruncTwoVar k) : (a*b).c1 = a.c0*b.c1+a.c1*b.c0 := rfl
@[simp] theorem T_mul2 (a b : TruncTwoVar k) : (a*b).c2 = a.c0*b.c2+a.c2*b.c0 := rfl

def witness3 : TruncTwoVar k →ₗ[k] TruncTwoVar k →ₗ[k] TruncTwoVar k →ₗ[k] AlgDual k (TruncTwoVar k) :=
  { toFun := fun a =>
      { toFun := fun b =>
          { toFun := fun c =>
              ⟨{ toFun := fun d => (a.c1*c.c2-a.c2*c.c1)*(b.c1*d.c2-b.c2*d.c1)
                 map_add' := by intros; simp; ring
                 map_smul' := by intros; simp [smul_eq_mul]; ring }⟩
            map_add' := by
              intro x y
              apply dual_ext
              intro d
              change (a.c1*(x+y).c2-a.c2*(x+y).c1)*(b.c1*d.c2-b.c2*d.c1) = (a.c1*x.c2-a.c2*x.c1)*(b.c1*d.c2-b.c2*d.c1) + (a.c1*y.c2-a.c2*y.c1)*(b.c1*d.c2-b.c2*d.c1)
              simp; ring
            map_smul' := by
              intro s x
              apply dual_ext
              intro d
              change (a.c1*(s • x).c2-a.c2*(s • x).c1)*(b.c1*d.c2-b.c2*d.c1) = s * ((a.c1*x.c2-a.c2*x.c1)*(b.c1*d.c2-b.c2*d.c1))
              simp; ring }
        map_add' := by
          intro x y
          apply LinearMap.ext
          intro c
          apply dual_ext
          intro d
          change (a.c1*c.c2-a.c2*c.c1)*((x+y).c1*d.c2-(x+y).c2*d.c1) = (a.c1*c.c2-a.c2*c.c1)*(x.c1*d.c2-x.c2*d.c1) + (a.c1*c.c2-a.c2*c.c1)*(y.c1*d.c2-y.c2*d.c1)
          simp; ring
        map_smul' := by
          intro s x
          apply LinearMap.ext
          intro c
          apply dual_ext
          intro d
          change (a.c1*c.c2-a.c2*c.c1)*((s • x).c1*d.c2-(s • x).c2*d.c1) = s * ((a.c1*c.c2-a.c2*c.c1)*(x.c1*d.c2-x.c2*d.c1))
          simp; ring }
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro b
      apply LinearMap.ext
      intro c
      apply dual_ext
      intro d
      change ((x+y).c1*c.c2-(x+y).c2*c.c1)*(b.c1*d.c2-b.c2*d.c1) = (x.c1*c.c2-x.c2*c.c1)*(b.c1*d.c2-b.c2*d.c1) + (y.c1*c.c2-y.c2*c.c1)*(b.c1*d.c2-b.c2*d.c1)
      simp; ring
    map_smul' := by
      intro s x
      apply LinearMap.ext
      intro b
      apply LinearMap.ext
      intro c
      apply dual_ext
      intro d
      change ((s • x).c1*c.c2-(s • x).c2*c.c1)*(b.c1*d.c2-b.c2*d.c1) = s * ((x.c1*c.c2-x.c2*c.c1)*(b.c1*d.c2-b.c2*d.c1))
      simp; ring }

@[simp] theorem wit2_eval (a b d : DualNumbers k) :
    ((witness2 a b).toLinearMap d) = a.c1*b.c1*d.c1 := rfl
@[simp] theorem wit3_eval (a b c d : TruncTwoVar k) :
    ((witness3 a b c).toLinearMap d) = (a.c1*c.c2-a.c2*c.c1)*(b.c1*d.c2-b.c2*d.c1) := rfl

def coc2 : Harr2Cocycle k (DualNumbers k) (AlgDual k (DualNumbers k)) :=
  ⟨⟨witness2, by intros; apply dual_ext; intro d; simp; ring⟩,
    by intros; apply dual_ext; intro d; simp [harrD2]; ring⟩

def coc3 : Harr3Cocycle k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) :=
  ⟨⟨witness3, by intros; apply dual_ext; intro d; simp; ring,
    by intros; apply dual_ext; intro d; simp; ring⟩,
    by intros; apply dual_ext; intro d; simp [harrD3]; ring⟩

theorem nonzero2 (k : Type) [Field k] :
    ∃ c : Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)),
      c ≠ harr2Zero k (DualNumbers k) (AlgDual k (DualNumbers k)) := by
  let e : DualNumbers k := ⟨0,1⟩
  have he : e*e = 0 := by change DualNumbers.mk (0*0) (0*1+1*0) = ⟨0,0⟩; simp
  let v : Harr2 k (DualNumbers k) (AlgDual k (DualNumbers k)) → k :=
    Quot.lift (fun f => (f.val.toFun e e).toLinearMap e) (by
      intro f g ⟨h,hh⟩
      have H := congrArg (fun z : AlgDual k (DualNumbers k) => z.toLinearMap e) (hh e e)
      simp [harrD1, he] at H
      exact sub_eq_zero.mp H)
  refine ⟨Quot.mk _ coc2, fun h => ?_⟩
  have H := congrArg v h
  change (witness2 e e).toLinearMap e = 0 at H
  simp [e] at H

theorem nonzero3 (k : Type) [Field k] :
    ∃ c : Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)),
      c ≠ harr3Zero k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) := by
  let x : TruncTwoVar k := ⟨0,1,0⟩
  let y : TruncTwoVar k := ⟨0,0,1⟩
  have hxx : x*x = 0 := by change TruncTwoVar.mk (0*0) (0*1+1*0) (0*0+0*0) = ⟨0,0,0⟩; simp
  have hxy : x*y = 0 := by change TruncTwoVar.mk (0*0) (0*0+1*0) (0*1+0*0) = ⟨0,0,0⟩; simp
  have hyy : y*y = 0 := by change TruncTwoVar.mk (0*0) (0*0+0*0) (0*1+1*0) = ⟨0,0,0⟩; simp
  let v : Harr3 k (TruncTwoVar k) (AlgDual k (TruncTwoVar k)) → k :=
    Quot.lift (fun f => (f.val.toFun x x y).toLinearMap y) (by
      intro f g ⟨h,hh⟩
      have H := congrArg (fun z : AlgDual k (TruncTwoVar k) => z.toLinearMap y) (hh x x y)
      simp [harrD2, hxx, hxy, hyy] at H
      exact sub_eq_zero.mp H)
  refine ⟨Quot.mk _ coc3, fun h => ?_⟩
  have H := congrArg v h
  change (witness3 x x y).toLinearMap y = 0 at H
  simp [x,y] at H

theorem harr1_result (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (DualNumbers k) M] [IsScalarTower k (DualNumbers k) M] :
      Function.Injective (harr1EvalEps k M) ∧
      ∀ m : M, (∃ f : Harr1 k (DualNumbers k) M, harr1EvalEps k M f = m) ↔
        DualNumbers.eps k • m + DualNumbers.eps k • m = 0 := by
  let e := DualNumbers.eps k
  have he : e*e = 0 := by change DualNumbers.mk (0*0) (0*1+1*0) = ⟨0,0⟩; simp
  have decomp (a : DualNumbers k) : a = a.c0 • (1 : DualNumbers k) + a.c1 • e := by
    cases a with
    | mk a0 a1 =>
      change DualNumbers.mk a0 a1 = DualNumbers.mk (a0*1+a1*0) (a0*0+a1*1)
      simp
  have h1 (f : Harr1 k (DualNumbers k) M) : f.val 1 = 0 := by
    have H := f.property 1 1
    simpa [harrD1] using H
  have hf (f : Harr1 k (DualNumbers k) M) (a : DualNumbers k) : f.val a = a.c1 • f.val e := by
    conv_lhs => rw [decomp a]
    simp [h1]
  constructor
  · intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    rw [hf f a, hf g a]
    exact congrArg (fun v : M => a.c1 • v) h
  · intro m
    constructor
    · rintro ⟨f, rfl⟩
      simpa [harrD1, harr1EvalEps, ← show e = DualNumbers.eps k from rfl, he] using f.property e e
    · intro hm
      let f : DualNumbers k →ₗ[k] M :=
        { toFun := fun a => a.c1 • m
          map_add' := by intros; simp [add_smul]
          map_smul' := by intros; simp [mul_smul] }
      refine ⟨⟨f, ?_⟩, ?_⟩
      · intro a b
        change a • (b.c1 • m) - (a*b).c1 • m + b • (a.c1 • m) = 0
        rw [smul_comm a b.c1, smul_comm b a.c1, D_mul1, add_smul]
        have ha : a • m = a.c0 • m + a.c1 • (e • m) := by
          conv_lhs => rw [decomp a]
          rw [add_smul, smul_assoc, one_smul, smul_assoc]
        have hb : b • m = b.c0 • m + b.c1 • (e • m) := by
          conv_lhs => rw [decomp b]
          rw [add_smul, smul_assoc, one_smul, smul_assoc]
        rw [ha, hb]
        simp only [smul_add, ← mul_smul, mul_comm b.c1 a.c0, mul_comm b.c1 a.c1]
        have H := congrArg (fun v : M => (a.c1*b.c1) • v) hm
        rw [smul_add, smul_zero] at H
        abel_nf at H ⊢
        simpa using H
      · change (1 : k) • m = m
        exact one_smul k m

theorem etale_result (k M : Type) [Field k] [AddCommGroup M] [Module k M]
    [Module (k × k) M] [IsScalarTower k (k × k) M] :
      ∀ c : Harr2 k (k × k) M, c = harr2Zero k (k × k) M := by
  intro c
  induction c using Quot.inductionOn with
  | _ f =>
    let e : k × k := (1,0)
    let t : k × k := (0,1)
    let h : (k × k) →ₗ[k] M :=
      { toFun := fun a => e • f.val.toFun e a + t • f.val.toFun t a
        map_add' := by intros; simp [smul_add]; abel
        map_smul' := by intros; simp [smul_add, smul_comm e, smul_comm t] }
    have ec (a : k × k) : e*a = a.1 • e := by ext <;> simp [e]
    have tc (a : k × k) : t*a = a.2 • t := by ext <;> simp [t]
    have et : e+t = 1 := by ext <;> simp [e,t]
    have key (a b : k × k) (z : k × k) (s : k) (hz : z*a = s • z) (hz2 : z*z = z) :
        z • f.val.toFun a b =
          a • (z • f.val.toFun z b) - z • f.val.toFun z (a*b) + b • (z • f.val.toFun z a) := by
      have H := congrArg (fun m : M => z • m) (f.property z a b)
      simp only [harrD2, smul_sub, smul_add, smul_zero, ← mul_smul, hz2] at H
      rw [hz, map_smul, LinearMap.smul_apply, ← smul_comm s z, ← smul_assoc, ← hz,
        mul_comm z a, mul_smul, mul_comm z b, mul_smul] at H
      apply sub_eq_zero.mp
      convert H using 1; abel
    have ee : e*e = e := by ext <;> simp [e]
    have tt : t*t = t := by ext <;> simp [t]
    apply Quot.sound
    refine ⟨h, fun a b => ?_⟩
    change f.val.toFun a b - 0 = harrD1 h a b
    rw [sub_zero]
    have H := congrArg₂ (· + ·) (key a b e a.1 (ec a) ee) (key a b t a.2 (tc a) tt)
    rw [← add_smul, et, one_smul] at H
    unfold harrD1
    change _ = a • (e • f.val.toFun e b + t • f.val.toFun t b) -
      (e • f.val.toFun e (a*b) + t • f.val.toFun t (a*b)) +
      b • (e • f.val.toFun e a + t • f.val.toFun t a)
    rw [H, smul_add, smul_add]
    abel

end OMA.P_mo_478633

open OMA.P_mo_478633
theorem OMA.solution : type_of% @OMA.S_mo_478633.main := by
  refine ⟨ext_vanish, ?_, ?_, harr1_result, etale_result⟩
  · intro k _
    obtain ⟨c,hc⟩ := nonzero2 k
    refine ⟨dual_inj, ⟨c,hc⟩, ?_⟩
    intro X _ _ P ⟨e⟩
    apply hc
    apply e.injective
    exact (ext_vanish _ _ _ P dual_inj 1 _).trans (ext_vanish _ _ _ P dual_inj 1 _).symm
  · intro k _
    obtain ⟨c,hc⟩ := nonzero3 k
    refine ⟨dual_inj, ⟨c,hc⟩, ?_⟩
    intro X _ _ P ⟨e⟩
    apply hc
    apply e.injective
    exact (ext_vanish _ _ _ P dual_inj 2 _).trans (ext_vanish _ _ _ P dual_inj 2 _).symm
