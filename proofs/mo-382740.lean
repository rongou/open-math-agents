import OMAStatements.S_mo_382740
import Mathlib.Tactic

open OMA.S_mo_382740

namespace OMA.P_mo_382740

section General
variable {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
variable (s : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A) (S : H →ₗ[ℚ] H)
variable (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A)

theorem transfer (D : IsSuperDGA s d) (C : IsContraction s d S i p h) :
    (∀ a b c, transferredM2 i p (transferredM2 i p a b) c =
      transferredM2 i p a (transferredM2 i p b c)) ∧
    IsStasheffA4 S (transferredM2 i p) (transferredM3 S i p h) := by
  obtain ⟨ss, dd, ds, leib⟩ := D
  obtain ⟨SS, pi, di, pd, retract, si, ps, hs⟩ := C
  let q : A → A := fun x => i (p x)
  let T : A → A → A → A := fun x y z => h (x*y)*z - s x*h (y*z)
  have cyc (x y : A) (hx : d x = 0) (hy : d y = 0) : d (x*y) = 0 := by
    simp [leib, hx, hy]
  have dh (x : A) (hx : d x = 0) : d (h x) = x - q x := by
    simpa [hx, q] using (retract x).symm
  have dq (x : A) : d (q x) = 0 := di _
  have dl (x y : A) (hy : d y = 0) : p (d x*y) = 0 := by
    simpa [leib, hy] using pd (x*y)
  have dr (x y : A) (hx : d x = 0) : p (s x*d y) = 0 := by
    simpa [leib, hx] using pd (x*y)
  have qeq (x : A) : q x = x - d (h x) - h (d x) := by
    change i (p x) = _
    have := retract x
    calc
      i (p x) = x - (x - i (p x)) := by abel
      _ = _ := by rw [this]; abel
  have dt (x y z : A) (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) :
      d (T x y z) = x*q (y*z) - q (x*y)*z := by
    simp only [T, map_sub, leib, hz, hx, ds, ss, map_zero, neg_zero, zero_mul,
      mul_zero, add_zero, zero_add, dh _ (cyc _ _ hx hy), dh _ (cyc _ _ hy hz)]
    noncomm_ring
  constructor
  · intro a b c
    change p (q (i a*i b)*i c) = p (i a*q (i b*i c))
    have L := dl (h (i a*i b)) (i c) (di c)
    have R := dr (s (i a)) (h (i b*i c)) (by simp [ds, di])
    rw [dh _ (cyc _ _ (di a) (di b)), sub_mul, map_sub, sub_eq_zero] at L
    rw [ss, dh _ (cyc _ _ (di b) (di c)), mul_sub, map_sub, sub_eq_zero] at R
    rw [← L, ← R, mul_assoc]
  · intro a b c e
    simp only [transferredM2, transferredM3, ← si]
    change p (q (T (i a) (i b) (i c))*i e) + p (s (i a)*q (T (i b) (i c) (i e))) =
      p (T (q (i a*i b)) (i c) (i e)) - p (T (i a) (q (i b*i c)) (i e)) +
        p (T (i a) (i b) (q (i c*i e)))
    generalize hx : i a = x
    generalize hy : i b = y
    generalize hz : i c = z
    generalize hw : i e = w
    have dx : d x = 0 := hx ▸ di a
    have dy : d y = 0 := hy ▸ di b
    have dz : d z = 0 := hz ▸ di c
    have dw : d w = 0 := hw ▸ di e
    have L : p (q (T x y z)*w) = p ((T x y z - h (d (T x y z)))*w) := by
      rw [qeq (T x y z)]
      simp only [sub_mul, map_sub, dl _ _ dw, sub_zero]
    have R : p (s x*q (T y z w)) = p (s x*(T y z w - h (d (T y z w)))) := by
      rw [qeq (T y z w)]
      simp only [mul_sub, map_sub, dr _ _ dx, sub_zero]
    rw [L, R, dt _ _ _ dx dy dz, dt _ _ _ dy dz dw]
    have E : p (h (x*y)*(z*w - q (z*w)) - s (x*y - q (x*y))*h (z*w)) = 0 := by
      rw [← dh _ (cyc _ _ dz dw), ← dh _ (cyc _ _ dx dy)]
      simpa [leib, ds, ss, neg_mul, sub_eq_add_neg, add_comm] using pd (s (h (x*y))*h (z*w))
    have EE : (T x y z - h (x*q (y*z) - q (x*y)*z))*w +
        s x*(T y z w - h (y*q (z*w) - q (y*z)*w)) -
        (T (q (x*y)) z w - T x (q (y*z)) w + T x y (q (z*w))) =
        h (x*y)*(z*w - q (z*w)) - s (x*y - q (x*y))*h (z*w) := by
      simp only [T, map_sub, map_mul]
      noncomm_ring
    rw [← EE, map_sub, sub_eq_zero, map_add, map_add, map_sub] at E
    simpa only [map_sub] using E

theorem massey (D : IsSuperDGA s d) (C : IsContraction s d S i p h)
    (a b c : H) (ab : transferredM2 i p a b = 0) (bc : transferredM2 i p b c = 0) :
    d (h (i a*i b)*i c - i (S a)*h (i b*i c)) = 0 ∧
    ∀ u v : A, d u = i a*i b → d v = i b*i c →
      d (u*i c - i (S a)*v) = 0 ∧
      p (u*i c - i (S a)*v) - transferredM3 S i p h a b c =
        transferredM2 i p (p (u - h (i a*i b))) c -
        transferredM2 i p (S a) (p (v - h (i b*i c))) := by
  obtain ⟨ss, dd, ds, leib⟩ := D
  obtain ⟨SS, pi, di, pd, retract, si, ps, hs⟩ := C
  have dh (x y : H) (e : transferredM2 i p x y = 0) : d (h (i x*i y)) = i x*i y := by
    simp only [transferredM2] at e
    simpa [leib, di, e] using (retract (i x*i y)).symm
  have coc (u v : A) (hu : d u = i a*i b) (hv : d v = i b*i c) :
      d (u*i c - i (S a)*v) = 0 := by
    simp [leib, di, hu, hv, ← si, ss, ds, mul_assoc]
  refine ⟨coc _ _ (dh _ _ ab) (dh _ _ bc), ?_⟩
  intro u v hu hv
  refine ⟨coc _ _ hu hv, ?_⟩
  have eu (x : A) (ex : d x = 0) : p (i (p x)*i c) = p (x*i c) := by
    have e : d (h x) = x - i (p x) := by simpa [ex] using (retract x).symm
    have t := pd (h x*i c)
    simp only [leib, di, mul_zero, add_zero, e, sub_mul, map_sub, sub_eq_zero] at t
    exact t.symm
  have ev (x : A) (ex : d x = 0) : p (i (S a)*i (p x)) = p (i (S a)*x) := by
    have e : d (h x) = x - i (p x) := by simpa [ex] using (retract x).symm
    have t := pd (i a*h x)
    simp only [leib, di, zero_mul, zero_add, e, si, mul_sub, map_sub, sub_eq_zero] at t
    exact t.symm
  have exu : d (u - h (i a*i b)) = 0 := by rw [map_sub,hu,dh _ _ ab,sub_self]
  have exv : d (v - h (i b*i c)) = 0 := by rw [map_sub,hv,dh _ _ bc,sub_self]
  unfold transferredM3 transferredM2
  rw [eu _ exu, ev _ exv]
  simp only [sub_mul, mul_sub, map_sub]
  abel

theorem gauge (D : IsSuperDGA s d) (C : IsContraction s d S i p h)
    (f : H →ₗ[ℚ] H →ₗ[ℚ] H) (F : ∀ x y, S (f x y) = -f (S x) (S y)) :
    IsStasheffA4 S (transferredM2 i p) (fun a b c =>
      transferredM3 S i p h a b c + hochschildCoboundary S (transferredM2 i p) f a b c) := by
  have ⟨assoc, st⟩ := transfer s d S i p h D C
  let m := transferredM2 i p
  let t := transferredM3 S i p h
  have ma (x y z : H) : m (x+y) z = m x z + m y z := by simp [m, transferredM2, add_mul]
  have mb (x y z : H) : m x (y+z) = m x y + m x z := by simp [m, transferredM2, mul_add]
  have na (x y z : H) : m (x-y) z = m x z - m y z := by simp [m, transferredM2, sub_mul]
  have nb (x y z : H) : m x (y-z) = m x y - m x z := by simp [m, transferredM2, mul_sub]
  obtain ⟨SS, pi, di, pd, retract, si, ps, hs⟩ := C
  have sm (x y : H) : S (m x y) = m (S x) (S y) := by
    change S (p (i x*i y)) = p (i (S x)*i (S y))
    rw [← ps, map_mul, si, si]
  change IsStasheffA4 S m _
  intro a b c e
  have st' := st a b c e
  change m (t a b c) e + m (S a) (t b c e) =
    t (m a b) c e - t a (m b c) e + t a b (m c e) at st'
  change m (t a b c + hochschildCoboundary S m f a b c) e +
    m (S a) (t b c e + hochschildCoboundary S m f b c e) =
      (t (m a b) c e + hochschildCoboundary S m f (m a b) c e) -
      (t a (m b c) e + hochschildCoboundary S m f a (m b c) e) +
      (t a b (m c e) + hochschildCoboundary S m f a b (m c e))
  have as' : ∀ x y z, m (m x y) z = m x (m y z) := assoc
  simp only [ma, mb]
  calc
    _ = (m (t a b c) e + m (S a) (t b c e)) +
      (m (hochschildCoboundary S m f a b c) e +
        m (S a) (hochschildCoboundary S m f b c e)) := by abel
    _ = _ := by
      rw [st']
      simp only [hochschildCoboundary, ma, mb, na, nb, sm, as']
      abel

end General

theorem ep_add (a b : PeriodicEnd3) : a+b = ⟨a.e0+b.e0,a.e1+b.e1,a.o0+b.o0,a.o1+b.o1⟩ := rfl
theorem tp_add (a b : TruncPoly3) : a+b = ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2⟩ := rfl
theorem ep_sub (a b : PeriodicEnd3) : a-b = ⟨a.e0-b.e0,a.e1-b.e1,a.o0-b.o0,a.o1-b.o1⟩ := rfl
theorem tp_sub (a b : TruncPoly3) : a-b = ⟨a.c0-b.c0,a.c1-b.c1,a.c2-b.c2⟩ := rfl
theorem ep_neg (a : PeriodicEnd3) : -a = ⟨-a.e0,-a.e1,-a.o0,-a.o1⟩ := rfl
theorem tp_neg (a : TruncPoly3) : -a = ⟨-a.c0,-a.c1,-a.c2⟩ := rfl
theorem tp_zero : (0 : TruncPoly3) = ⟨0,0,0⟩ := rfl
theorem ep_zero : (0 : PeriodicEnd3) = ⟨0,0,0,0⟩ := rfl
theorem ep_mul (a b : PeriodicEnd3) : a*b = ⟨a.e0*b.e0+a.o0*b.o1,a.e1*b.e1+a.o1*b.o0,a.e0*b.o0+a.o0*b.e1,a.e1*b.o1+a.o1*b.e0⟩ := rfl
theorem tp_mul (a b : TruncPoly3) : a*b = ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,a.c0*b.c2+a.c1*b.c1+a.c2*b.c0⟩ := rfl
theorem sig (a : PeriodicEnd3) : periodicSigma a = ⟨a.e0,a.e1,-a.o0,-a.o1⟩ := rfl
theorem dif (a : PeriodicEnd3) : periodicDiff a = ⟨⟨0,a.o1.c0,a.o1.c1+a.o0.c0⟩,⟨0,a.o1.c0,a.o0.c0+a.o1.c1⟩,⟨0,a.e1.c0-a.e0.c0,a.e1.c1-a.e0.c1⟩,⟨0,0,a.e0.c0-a.e1.c0⟩⟩ := rfl
theorem inc (x : ExtSpace3) : extInc x = ⟨⟨x.1.1,0,x.1.2⟩,⟨x.1.1,0,0⟩,⟨x.2.1,0,0⟩,⟨0,-x.2.1,x.2.2⟩⟩ := rfl
theorem proj (a : PeriodicEnd3) : extProj a = ((a.e0.c0,a.e0.c2-a.e1.c2),(a.o0.c0,a.o0.c1+a.o1.c2)) := rfl
theorem hom (a : PeriodicEnd3) : extHom a = ⟨⟨0,0,0⟩,⟨a.o0.c1,a.o0.c2,0⟩,⟨0,0,0⟩,⟨a.e0.c1,a.e1.c2,0⟩⟩ := rfl
theorem es (x : ExtSpace3) : extSigma x = (x.1,(-x.2.1,-x.2.2)) := rfl

theorem concreteD : IsSuperDGA periodicSigma periodicDiff := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    intros
    simp only [sig,dif,ep_add,tp_add,ep_neg,tp_neg,ep_zero,tp_zero,ep_mul,tp_mul,PeriodicEnd3.mk.injEq,TruncPoly3.mk.injEq]
    repeat' constructor
    all_goals ring

theorem concreteC : IsContraction periodicSigma periodicDiff extSigma extInc extProj extHom := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    intros
    simp only [sig,dif,inc,proj,hom,es,ep_add,tp_add,ep_sub,tp_sub,ep_neg,tp_neg,ep_zero,tp_zero,PeriodicEnd3.mk.injEq,TruncPoly3.mk.injEq,Prod.mk.injEq,Prod.neg_mk,Prod.zero_eq_mk]
    try (apply Prod.ext <;> apply Prod.ext <;> simp)
    repeat' constructor
    all_goals ring
end OMA.P_mo_382740

open OMA.P_mo_382740

theorem OMA.solution : type_of% @OMA.S_mo_382740.main := by
  refine ⟨fun A H _ _ _ _ s d S i p h D C => transfer s d S i p h D C,
    fun A H _ _ _ _ s d S i p h D C => massey s d S i p h D C,
    fun A H _ _ _ _ s d S i p h D C => gauge s d S i p h D C, ?_⟩
  refine ⟨concreteD, concreteC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [hom,inc,ep_zero,tp_zero,PeriodicEnd3.mk.injEq,TruncPoly3.mk.injEq]
  · intro a
    simp [proj,hom,Prod.zero_eq_mk]
  · intro a
    simp only [hom,ep_zero,tp_zero]
  · norm_num [transferredM2,inc,proj,extY,ep_mul,tp_mul,tp_add]
  · norm_num [transferredM3,inc,proj,hom,es,extY,extZ,ep_mul,tp_mul,tp_add,ep_sub,tp_sub]
  · norm_num [extZ]
  · intro f F
    have e : extSigma (f extY extY) = -f extY extY := by
      have sy : extSigma extY = -extY := by norm_num [es,extY]
      simpa [sy] using F extY extY
    have ey : (f extY extY).1.1 = 0 := by
      have ee := congrArg (fun x : ExtSpace3 => x.1.1) e
      change (f extY extY).1.1 = -(f extY extY).1.1 at ee
      linarith
    have m2yy : transferredM2 extInc extProj extY extY = 0 := by
      norm_num [transferredM2,inc,proj,extY,ep_mul,tp_mul,tp_add]
    have m3yyy : transferredM3 extSigma extInc extProj extHom extY extY extY = -extZ := by
      norm_num [transferredM3,inc,proj,hom,es,extY,extZ,ep_mul,tp_mul,tp_add,ep_sub,tp_sub]
    rw [m3yyy]
    intro eq
    simp only [hochschildCoboundary,m2yy,map_zero,LinearMap.zero_apply,sub_zero,add_zero] at eq
    have k := congrArg (fun x : ExtSpace3 => x.1.1) eq
    norm_num [transferredM2,inc,proj,es,extY,extZ,ep_mul,tp_mul,tp_add,ey] at k
