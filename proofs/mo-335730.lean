import OMAStatements.S_mo_335730
import Mathlib

open OMA.S_mo_335730

namespace OMA.P_mo_335730

section General
variable (k A : Type) [Field k] [Ring A] [Algebra k A]
variable (T : Type) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]
variable {M N P : Type}
variable [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
variable [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
variable [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]

lemma exactD (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (h : LinearMap.range f = LinearMap.ker g) (hg : Function.Surjective g)
    (hf : Function.Surjective (homPrecomp k A T f)) :
    Function.Injective (DHom.map k A T f) ∧
    LinearMap.range (DHom.map k A T f) = LinearMap.ker (DHom.map k A T g) ∧
    Function.Surjective (DHom.map k A T g) := by
  have hi : Function.Injective (homPrecomp k A T g) := by
    intro a b hab
    ext x
    obtain ⟨y, rfl⟩ := hg x
    exact LinearMap.congr_fun hab y
  have he : LinearMap.range (homPrecomp k A T g) = LinearMap.ker (homPrecomp k A T f) := by
    ext a
    constructor
    · rintro ⟨b, rfl⟩
      apply LinearMap.mem_ker.mpr
      ext x
      have hx : f x ∈ LinearMap.ker g := h ▸ LinearMap.mem_range_self f x
      change b (g (f x)) = 0
      rw [LinearMap.mem_ker.mp hx, map_zero]
    · intro ha
      have hh : LinearMap.ker g ≤ LinearMap.ker a := by
        rw [← h]
        rintro x ⟨y, rfl⟩
        exact LinearMap.congr_fun (LinearMap.mem_ker.mp ha) y
      refine ⟨((LinearMap.ker g).liftQ a hh).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap, ?_⟩
      ext x
      change ((LinearMap.ker g).liftQ a hh) ((g.quotKerEquivOfSurjective hg).symm (g x)) = a x
      rw [← show (g.quotKerEquivOfSurjective hg) ((LinearMap.ker g).mkQ x) = g x from rfl,
        LinearEquiv.symm_apply_apply]
      rfl
  unfold DHom.map
  refine ⟨LinearMap.dualMap_injective_of_surjective hf, ?_, LinearMap.dualMap_surjective_of_injective hi⟩
  change LinearMap.range (homPrecomp k A T f).dualMap = LinearMap.ker (homPrecomp k A T g).dualMap
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, LinearMap.ker_dualMap_eq_dualAnnihilator_range, he]

noncomputable def powerD (n : ℕ) : DHom k A T (Fin n → T) ≃ₗ[k]
    (Fin n → Module.Dual k (Module.End A T)) :=
  (LinearMap.lsum A (fun _ : Fin n => T) k).dualMap.trans
    (LinearMap.lsum k (fun _ : Fin n => Module.End A T) k).symm
end General

section Concrete
variable {k : Type} [Field k]

def tri (a b c : k) : T2 k := ⟨!![a,0;b,c], rfl⟩
def p (x y : k) : ModP k := ⟨![x,y]⟩
def s (x : k) : ModS0 k := ⟨x⟩
def t (x : k) : ModS1 k := ⟨x⟩

lemma p_eta (v : ModP k) : p (v.val 0) (v.val 1) = v := by
  cases v with
  | mk v =>
    unfold p
    apply congrArg ModP.mk
    funext i
    fin_cases i <;> rfl

lemma p_eq {v w : ModP k} (h0 : v.val 0 = w.val 0) (h1 : v.val 1 = w.val 1) : v = w := by
  rw [← p_eta v, ← p_eta w, h0, h1]

@[simp] lemma tri_s (a b c x : k) : tri a b c • s x = s (a*x) := rfl
@[simp] lemma tri_t (a b c x : k) : tri a b c • t x = t (c*x) := rfl

lemma tri_eta (m : T2 k) : tri (m.1 0 0) (m.1 1 0) (m.1 1 1) = m := by
  have hm : m.1 0 1 = 0 := m.2
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tri, hm]

lemma act0 (m : T2 k) (v : ModP k) :
    (m • v).val 0 = m.1 0 0*v.val 0+m.1 0 1*v.val 1 := by
  change (m.1.mulVec v.val) 0 = _
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma act1 (m : T2 k) (v : ModP k) :
    (m • v).val 1 = m.1 1 0*v.val 0+m.1 1 1*v.val 1 := by
  change (m.1.mulVec v.val) 1 = _
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma tri_act0 (a b c : k) (v : ModP k) :
    (tri a b c • v).val 0 = a*v.val 0 := by
  rw [act0]
  change a*v.val 0+0*v.val 1 = _
  simp

lemma tri_act1 (a b c : k) (v : ModP k) :
    (tri a b c • v).val 1 = b*v.val 0+c*v.val 1 := by
  rw [act1]
  rfl

@[simp] lemma p0 (x y : k) : (p x y).val 0 = x := rfl
@[simp] lemma p1 (x y : k) : (p x y).val 1 = y := rfl

@[simp] lemma tri_p (a b c x y : k) :
    tri a b c • p x y = p (a*x) (b*x+c*y) := by
  apply p_eq
  · rw [tri_act0]
    rfl
  · rw [tri_act1]
    rfl

def endOf (a b c : k) : Module.End (T2 k) (T_APR k) where
  toFun v := (p (a*v.1.val 0) (a*v.1.val 1), s (b*v.1.val 0+c*v.2.val))
  map_add' v w := by
    apply Prod.ext
    · apply p_eq
      · change a*(v.1.val 0+w.1.val 0) = a*v.1.val 0+a*w.1.val 0
        ring
      · change a*(v.1.val 1+w.1.val 1) = a*v.1.val 1+a*w.1.val 1
        ring
    · apply congrArg ModS0.mk
      change b*(v.1.val 0+w.1.val 0)+c*(v.2.val+w.2.val) = (b*v.1.val 0+c*v.2.val)+(b*w.1.val 0+c*w.2.val)
      ring
  map_smul' m v := by
    apply Prod.ext
    · apply p_eq
      · change a*(m • v.1).val 0 = (m • p (a*v.1.val 0) (a*v.1.val 1)).val 0
        rw [act0,act0]
        simp only [p0,p1]
        ring
      · change a*(m • v.1).val 1 = (m • p (a*v.1.val 0) (a*v.1.val 1)).val 1
        rw [act1,act1]
        simp only [p0,p1]
        ring
    · apply congrArg ModS0.mk
      change b*(m • v.1).val 0+c*(m.1 0 0*v.2.val) = m.1 0 0*(b*v.1.val 0+c*v.2.val)
      rw [act0]
      have hm : m.1 0 1 = 0 := m.2
      rw [hm]
      ring

@[simp] lemma p_zero : (p (0:k) 0) = 0 := by apply p_eq <;> rfl
@[simp] lemma s_zero : s (0:k) = 0 := rfl
@[simp] lemma t_zero : t (0:k) = 0 := rfl
@[simp] lemma p_add (x y a b : k) : p x y + p a b = p (x+a) (y+b) := by apply p_eq <;> rfl
@[simp] lemma s_add (x a : k) : s x + s a = s (x+a) := rfl
@[simp] lemma prod_act (m : T2 k) (x : ModP k) (y : ModS0 k) :
    m • (x,y) = (m • x,m • y) := rfl
@[simp] lemma prod_add' (x a : ModP k) (y b : ModS0 k) :
    (x,y) + (a,b) = (x+a,y+b) := rfl

lemma end_formula (f : Module.End (T2 k) (T_APR k)) :
    f = endOf ((f (p 1 0,s 0)).1.val 0) (f (p 1 0,s 0)).2.val (f (p 0 0,s 1)).2.val := by
  let u := f (p 1 0,s 0)
  let v := f (p 0 0,s 1)
  have hv : tri (0:k) 1 0 • v = 0 := by
    rw [← map_smul]
    simp
    exact map_zero f
  have hv0 : v.1.val 0 = 0 := by
    have h := congrArg (fun w : T_APR k => w.1.val 1) hv
    change (tri (0:k) 1 0 • v.1).val 1 = 0 at h
    rw [tri_act1] at h
    simpa using h
  apply LinearMap.ext
  intro w
  obtain ⟨w,⟨z⟩⟩ := w
  rw [← p_eta w]
  change f (p (w.val 0) (w.val 1),s z) = _
  generalize w.val 0 = x
  generalize w.val 1 = y
  have hx : (p x y, s z) = tri x y 0 • (p 1 0,s 0) + tri z 0 0 • (p 0 0,s 1) := by simp
  calc
    f (p x y,s z) = tri x y 0 • u + tri z 0 0 • v := by rw [hx,map_add,map_smul,map_smul]
    _ = _ := by
      apply Prod.ext
      · apply p_eq
        · change (tri x y 0 • u.1).val 0+(tri z 0 0 • v.1).val 0 = u.1.val 0*x
          rw [tri_act0,tri_act0]
          simp [hv0,mul_comm]
        · change (tri x y 0 • u.1).val 1+(tri z 0 0 • v.1).val 1 = u.1.val 0*y
          rw [tri_act1,tri_act1]
          simp [mul_comm]
      · apply congrArg ModS0.mk
        change x*u.2.val+z*v.2.val = u.2.val*x+v.2.val*z
        ring

def endHom : T2 k →+* Module.End (T2 k) (T_APR k) where
  toFun m := endOf (m.1 0 0) (m.1 1 0) (m.1 1 1)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · apply p_eq <;> change _ = _ <;> simp [endOf,p,Matrix.one_apply]
    · apply congrArg ModS0.mk
      change (1 : Matrix (Fin 2) (Fin 2) k) 1 0*v.1.val 0+(1 : Matrix (Fin 2) (Fin 2) k) 1 1*v.2.val = v.2.val
      simp
  map_zero' := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · apply p_eq <;> change (0:k)*_ = 0 <;> simp
    · apply congrArg ModS0.mk
      change (0:k)*v.1.val 0+0*v.2.val = 0
      ring
  map_add' m n := by
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · apply p_eq
      · change (m.1 0 0+n.1 0 0)*v.1.val 0 = m.1 0 0*v.1.val 0+n.1 0 0*v.1.val 0
        ring
      · change (m.1 0 0+n.1 0 0)*v.1.val 1 = m.1 0 0*v.1.val 1+n.1 0 0*v.1.val 1
        ring
    · apply congrArg ModS0.mk
      change (m.1 1 0+n.1 1 0)*v.1.val 0+(m.1 1 1+n.1 1 1)*v.2.val =
        (m.1 1 0*v.1.val 0+m.1 1 1*v.2.val)+(n.1 1 0*v.1.val 0+n.1 1 1*v.2.val)
      ring
  map_mul' m n := by
    have hm : m.1 0 1 = 0 := m.2
    have hn : n.1 0 1 = 0 := n.2
    apply LinearMap.ext
    intro v
    apply Prod.ext
    · apply p_eq
      · change (m.1*n.1) 0 0*v.1.val 0 = m.1 0 0*(n.1 0 0*v.1.val 0)
        simp [Matrix.mul_apply,Fin.sum_univ_two,hm,mul_assoc]
      · change (m.1*n.1) 0 0*v.1.val 1 = m.1 0 0*(n.1 0 0*v.1.val 1)
        simp [Matrix.mul_apply,Fin.sum_univ_two,hm,mul_assoc]
    · apply congrArg ModS0.mk
      change (m.1*n.1) 1 0*v.1.val 0+(m.1*n.1) 1 1*v.2.val =
        m.1 1 0*(n.1 0 0*v.1.val 0)+m.1 1 1*(n.1 1 0*v.1.val 0+n.1 1 1*v.2.val)
      simp [Matrix.mul_apply,Fin.sum_univ_two,hn]
      ring

noncomputable def endEquiv : Module.End (T2 k) (T_APR k) ≃+* T2 k :=
  (RingEquiv.ofBijective endHom (by
    constructor
    · intro m n h
      have h0 := congrArg (fun f : Module.End (T2 k) (T_APR k) => (f (p 1 0,s 0)).1.val 0) h
      have h1 := congrArg (fun f : Module.End (T2 k) (T_APR k) => (f (p 1 0,s 0)).2.val) h
      have h2 := congrArg (fun f : Module.End (T2 k) (T_APR k) => (f (p 0 0,s 1)).2.val) h
      change m.1 0 0*1 = n.1 0 0*1 at h0
      change m.1 1 0*1+m.1 1 1*0 = n.1 1 0*1+n.1 1 1*0 at h1
      change m.1 1 0*0+m.1 1 1*1 = n.1 1 0*0+n.1 1 1*1 at h2
      simp at h0 h1 h2
      rw [← tri_eta m, ← tri_eta n, h0,h1,h2]
    · intro f
      refine ⟨tri ((f (p 1 0,s 0)).1.val 0) (f (p 1 0,s 0)).2.val (f (p 0 0,s 1)).2.val, ?_⟩
      exact (end_formula f).symm)).symm

lemma preSurj : Function.Surjective (homPrecomp k (T2 k) (T_APR k) (iotaP k)) := by
  intro f
  let u := f (t 1)
  refine ⟨(endOf (u.1.val 1) 0 0).comp (LinearMap.inl _ _ _), ?_⟩
  apply LinearMap.ext
  rintro ⟨a⟩
  change endOf (u.1.val 1) 0 0 (p 0 a,0) = f (t a)
  have h : t a = tri 0 0 a • t 1 := by simp
  rw [h,map_smul]
  apply Prod.ext
  · apply p_eq
    · change u.1.val 1*0 = (tri 0 0 a • u.1).val 0
      rw [tri_act0]
      ring
    · change u.1.val 1*a = (tri 0 0 a • u.1).val 1
      rw [tri_act1]
      ring
  · apply congrArg ModS0.mk
    change 0*0+0*0 = 0*u.2.val
    ring

lemma preNotSurj : ¬ Function.Surjective (homPrecomp k (T2 k) (ModS1 k) (iotaP k)) := by
  intro h
  obtain ⟨f,hf⟩ := h LinearMap.id
  have hh := LinearMap.congr_fun hf (t 1)
  change f (p 0 1) = t 1 at hh
  have hp : p (0:k) 1 = tri (0:k) 1 0 • p (1:k) 0 := by simp
  rw [hp,map_smul] at hh
  have he := congrArg ModS1.val hh
  change 0*(f (p 1 0)).val = 1 at he
  simp at he

end Concrete
end OMA.P_mo_335730

open OMA.P_mo_335730

theorem OMA.solution : type_of% @OMA.S_mo_335730.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A _ _ _ T _ _ _ _
    refine ⟨?_, ?_, ?_⟩
    · intros; rfl
    · intros; rfl
    · intro M N P _ _ _ _ _ _ _ _ _ _ _ _ f g _ h hg hf
      exact exactD k A T f g h hg hf
  · intro k A _ _ _ T _ _ _ _
    refine ⟨fun n => ⟨powerD k A T n⟩, ?_⟩
    intro X _ _ _ _ ⟨n,m,f,g,hi,h,hg,hf⟩
    have ⟨h1,h2,h3⟩ := exactD k A T f g h hg hf
    exact ⟨n,m,(powerD k A T n).toLinearMap.comp (DHom.map k A T f),
      (powerD k A T m).toLinearMap.comp ((DHom.map k A T g).comp (powerD k A T n).symm.toLinearMap),
      (powerD k A T n).injective.comp h1, by
        ext x
        constructor
        · rintro ⟨y,rfl⟩
          apply LinearMap.mem_ker.mpr
          have hh := LinearMap.mem_range_self (DHom.map k A T f) y
          rw [h2] at hh
          simpa using LinearMap.mem_ker.mp hh
        · intro hx
          have hh : (powerD k A T n).symm x ∈ LinearMap.ker (DHom.map k A T g) := by
            apply LinearMap.mem_ker.mpr
            apply (powerD k A T m).injective
            simpa using LinearMap.mem_ker.mp hx
          rw [← h2] at hh
          obtain ⟨y,hy⟩ := hh
          exact ⟨y, by simp [hy]⟩,
      (powerD k A T m).surjective.comp (h3.comp (powerD k A T n).symm.surjective)⟩
  · intro k _
    have hi : Function.Injective (iotaP k) := by
      intro a b h
      cases a; cases b
      exact congrArg ModS1.mk (congrArg (fun v => v.val 1) h)
    have hg : Function.Surjective (piP k) := fun a => ⟨p a.val 0, by cases a; rfl⟩
    have he : LinearMap.range (iotaP k) = LinearMap.ker (piP k) := by
      ext x
      constructor
      · rintro ⟨a,rfl⟩
        exact LinearMap.mem_ker.mpr rfl
      · intro h
        exact ⟨⟨x.val 1⟩, p_eq ((congrArg ModS0.val (LinearMap.mem_ker.mp h)).symm) rfl⟩
    have ⟨ha,hb,hc⟩ := exactD k (T2 k) (T_APR k) (iotaP k) (piP k) he hg preSurj
    exact ⟨hi,he,hg,⟨endEquiv⟩,preSurj,ha,hb,hc,preNotSurj⟩
