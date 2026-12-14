import OMAStatements.S_mo_267415

open OMA.S_mo_267415

namespace OMA.P_mo_267415

variable {R : Type*} [CommRing R] {x y z : R}

@[simp] lemma qa (a b : QuadExt R x) : a + b = ⟨a.re+b.re,a.im+b.im⟩ := rfl
@[simp] lemma qm (a b : QuadExt R x) : a * b = ⟨a.re*b.re+x*a.im*b.im,a.re*b.im+a.im*b.re⟩ := rfl
@[simp] lemma qn (a : QuadExt R x) : -a = ⟨-a.re,-a.im⟩ := rfl
@[simp] lemma qz : (0 : QuadExt R x) = ⟨0,0⟩ := rfl
@[simp] lemma qo : (1 : QuadExt R x) = ⟨1,0⟩ := rfl
lemma qe {a b : QuadExt R x} (h : a.re=b.re) (k : a.im=b.im) : a=b := by
  cases a; cases b; cases h; cases k; rfl
@[simp] lemma ca (r : R) : algebraMap R (CubeCover R x y z) r = mkCube r 0 0 0 0 0 0 0 := rfl
@[simp] lemma cs (r : R) (a : CubeCover R x y z) : r • a =
    mkCube (r*a.re.re.re) (r*a.re.re.im) (r*a.re.im.re) (r*a.im.re.re)
      (r*a.im.im.re) (r*a.im.re.im) (r*a.re.im.im) (r*a.im.im.im) := rfl
@[simp] lemma ba (a b : BidoubleCover R x y z) : a + b = ⟨a.a0+b.a0,a.a1+b.a1,a.a2+b.a2,a.a3+b.a3⟩ := rfl
@[simp] lemma bm (a b : BidoubleCover R x y z) : a*b =
    ⟨a.a0*b.a0+y*z*a.a1*b.a1+z*x*a.a2*b.a2+x*y*a.a3*b.a3,
      a.a0*b.a1+a.a1*b.a0+x*(a.a2*b.a3+a.a3*b.a2),
      a.a0*b.a2+a.a2*b.a0+y*(a.a3*b.a1+a.a1*b.a3),
      a.a0*b.a3+a.a3*b.a0+z*(a.a1*b.a2+a.a2*b.a1)⟩ := rfl
@[simp] lemma bo : (1 : BidoubleCover R x y z) = ⟨1,0,0,0⟩ := rfl
@[simp] lemma bs (r : R) (a : BidoubleCover R x y z) : r • a = ⟨r*a.a0,r*a.a1,r*a.a2,r*a.a3⟩ := rfl
@[simp] lemma br (r : R) : algebraMap R (BidoubleCover R x y z) r = ⟨r,0,0,0⟩ := rfl
@[simp] lemma oa (u v : OddPart R x y z) : u+v = ⟨u.u0+v.u0,u.u1+v.u1,u.u2+v.u2,u.u3+v.u3⟩ := rfl
@[simp] lemma on (u : OddPart R x y z) : -u = ⟨-u.u0,-u.u1,-u.u2,-u.u3⟩ := rfl
@[simp] lemma os (a : BidoubleCover R x y z) (u : OddPart R x y z) : a • u =
    ⟨a.a0*u.u0+a.a1*u.u1+a.a2*u.u2+a.a3*u.u3,
      a.a0*u.u1+y*z*a.a1*u.u0+z*a.a2*u.u3+y*a.a3*u.u2,
      a.a0*u.u2+z*x*a.a2*u.u0+x*a.a3*u.u1+z*a.a1*u.u3,
      a.a0*u.u3+x*y*a.a3*u.u0+y*a.a1*u.u2+x*a.a2*u.u1⟩ := rfl

def E1 : CubeCover R x y z ≃ₐ[R] CubeCover R x y z where
  toFun := σ₁
  invFun := σ₁
  left_inv a := by apply qe <;> apply qe <;> apply qe <;> simp [σ₁,mkCube]
  right_inv a := by apply qe <;> apply qe <;> apply qe <;> simp [σ₁,mkCube]
  map_mul' a b := by apply qe <;> apply qe <;> apply qe <;> simp [σ₁,mkCube] <;> ring
  map_add' a b := by apply qe <;> apply qe <;> apply qe <;> simp [σ₁,mkCube] <;> ring
  commutes' r := by simp [σ₁,mkCube]
def E2 : CubeCover R x y z ≃ₐ[R] CubeCover R x y z where
  toFun := σ₂
  invFun := σ₂
  left_inv a := by apply qe <;> apply qe <;> apply qe <;> simp [σ₂,mkCube]
  right_inv a := by apply qe <;> apply qe <;> apply qe <;> simp [σ₂,mkCube]
  map_mul' a b := by apply qe <;> apply qe <;> apply qe <;> simp [σ₂,mkCube] <;> ring
  map_add' a b := by apply qe <;> apply qe <;> apply qe <;> simp [σ₂,mkCube] <;> ring
  commutes' r := by simp [σ₂,mkCube]
def E3 : CubeCover R x y z ≃ₐ[R] CubeCover R x y z where
  toFun := σ₃
  invFun := σ₃
  left_inv a := by apply qe <;> apply qe <;> apply qe <;> simp [σ₃,mkCube]
  right_inv a := by apply qe <;> apply qe <;> apply qe <;> simp [σ₃,mkCube]
  map_mul' a b := by apply qe <;> apply qe <;> apply qe <;> simp [σ₃,mkCube] <;> ring
  map_add' a b := by apply qe <;> apply qe <;> apply qe <;> simp [σ₃,mkCube] <;> ring
  commutes' r := by simp [σ₃,mkCube]

@[simp] lemma e1_apply (a : CubeCover R x y z) : E1 a = σ₁ a := rfl
@[simp] lemma e2_apply (a : CubeCover R x y z) : E2 a = σ₂ a := rfl
@[simp] lemma e3_apply (a : CubeCover R x y z) : E3 a = σ₃ a := rfl

lemma kill_neg (h : IsUnit (2:R)) (a : R) (ha : -a = a) : a = 0 := by
  apply h.mul_left_cancel
  rw [mul_zero,two_mul]
  calc a+a = -a+a := congrArg (fun t => t+a) ha.symm
       _ = 0 := neg_add_cancel a

lemma invplus (h : IsUnit (2:R)) (a : CubeCover R x y z) : τ a = a ↔ ∃ b, toCube b = a := by
  rcases a with ⟨⟨⟨a0,a1⟩,⟨a2,a12⟩⟩,⟨⟨a3,a31⟩,⟨a23,a123⟩⟩⟩
  constructor
  · intro ha
    simp [τ,σ₁,σ₂,σ₃,mkCube] at ha
    rcases ha with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    refine ⟨⟨a0,a23,a31,a12⟩,?_⟩
    simp [toCube,mkCube,kill_neg h _ h1,kill_neg h _ h2,kill_neg h _ h3,kill_neg h _ h4]
  · rintro ⟨b,hb⟩
    rw [← hb]
    simp [τ,σ₁,σ₂,σ₃,toCube,mkCube]
lemma invminus (h : IsUnit (2:R)) (a : CubeCover R x y z) : τ a = -a ↔ ∃ b, oddToCube b = a := by
  rcases a with ⟨⟨⟨a0,a1⟩,⟨a2,a12⟩⟩,⟨⟨a3,a31⟩,⟨a23,a123⟩⟩⟩
  constructor
  · intro ha
    simp [τ,σ₁,σ₂,σ₃,mkCube] at ha
    rcases ha with ⟨⟨h0,h12⟩,⟨h31,h23⟩⟩
    refine ⟨⟨a123,a1,a2,a3⟩,?_⟩
    simp [oddToCube,mkCube,kill_neg h _ h0.symm,kill_neg h _ h12.symm,kill_neg h _ h31.symm,kill_neg h _ h23.symm]
  · rintro ⟨b,hb⟩
    rw [← hb]
    simp [τ,σ₁,σ₂,σ₃,oddToCube,mkCube]

def pair (u : OddPart R x y z) : BidoubleCover R x y z →ₗ[R] R where
  toFun a := u.u0*a.a0+u.u1*a.a1+u.u2*a.a2+u.u3*a.a3
  map_add' a b := by simp [ba] <;> ring
  map_smul' r a := by simp [bs,smul_eq_mul] <;> ring
def phi : OddPart R x y z ≃ₗ[BidoubleCover R x y z] DualModule R x y z where
  toFun := pair
  invFun f := ⟨f 1, f (w₁ R x y z), f (w₂ R x y z), f (w₃ R x y z)⟩
  left_inv u := by cases u; simp [pair,w₁,w₂,w₃]
  right_inv f := by
    change (BidoubleCover R x y z →ₗ[R] R) at f
    apply LinearMap.ext
    intro a
    change f 1 * a.a0 + f (w₁ R x y z) * a.a1 + f (w₂ R x y z) * a.a2 + f (w₃ R x y z) * a.a3 = f a
    have ha : a.a0 • (1 : BidoubleCover R x y z) + a.a1 • w₁ R x y z + a.a2 • w₂ R x y z + a.a3 • w₃ R x y z = a := by cases a; simp [w₁,w₂,w₃]
    have hf := congrArg (fun b => f b) ha
    simp only [map_add,LinearMap.map_smul,smul_eq_mul] at hf
    change _ = f a at hf
    rw [← hf]
    ring
  map_add' u v := by apply LinearMap.ext; intro a; change (pair (u+v)) a = pair u a + pair v a; simp [pair]; ring
  map_smul' b u := by apply LinearMap.ext; intro a; change (pair (b • u)) a = pair u (b*a); simp [pair]; ring

@[simp] lemma pe (u : OddPart R x y z) (a : BidoubleCover R x y z) :
    phi u a = u.u0*a.a0+u.u1*a.a1+u.u2*a.a2+u.u3*a.a3 := rfl

lemma scaled (a : BidoubleCover R x y z) :
    toCube a * ((4:R) • (y₁ R x y z * y₂ R x y z * y₃ R x y z)) =
      oddToCube (⟨4*a.a0,4*y*z*a.a1,4*z*x*a.a2,4*x*y*a.a3⟩ : OddPart R x y z) := by
  apply qe <;> apply qe <;> apply qe <;> simp [toCube,oddToCube,y₁,y₂,y₃,mkCube] <;> ring
lemma otr (a b : BidoubleCover R x y z) : galoisTrace (a*b) =
    (4*a.a0)*b.a0+(4*y*z*a.a1)*b.a1+(4*z*x*a.a2)*b.a2+(4*x*y*a.a3)*b.a3 := by
  simp [galoisTrace,barσ₁,barσ₂,barσ₃]; ring
lemma solvecoef (k u : R) (h : IsUnit k) : ∃ r, k*r=u := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨↑v⁻¹*u, v.mul_inv_cancel_left u⟩

lemma trace_sol (h : IsUnit (2:R)) (hx : IsUnit x) (hy : IsUnit y) (hz : IsUnit z) (u : OddPart R x y z) :
    ∃! a : BidoubleCover R x y z,
      toCube a * ((4:R) • (y₁ R x y z * y₂ R x y z * y₃ R x y z)) = oddToCube u ∧
        ∀ b, galoisTrace (a*b) = phi u b := by
  have h4 : IsUnit (4:R) := by convert h.mul h using 1 <;> ring
  have h1 := (h4.mul hy).mul hz
  have h2 := (h4.mul hz).mul hx
  have h3 := (h4.mul hx).mul hy
  obtain ⟨a0,e0⟩ := solvecoef 4 u.u0 h4
  obtain ⟨a1,e1⟩ := solvecoef (4*y*z) u.u1 h1
  obtain ⟨a2,e2⟩ := solvecoef (4*z*x) u.u2 h2
  obtain ⟨a3,e3⟩ := solvecoef (4*x*y) u.u3 h3
  refine ⟨⟨a0,a1,a2,a3⟩,⟨?_,?_⟩,?_⟩
  · rw [scaled]
    simp [oddToCube,mkCube,e0,e1,e2,e3]
  · intro b
    rw [otr]
    simp [e0,e1,e2,e3]
  · intro b hb
    have hh := hb.1
    rw [scaled] at hh
    simp [oddToCube,mkCube] at hh
    rcases hh with ⟨⟨f1,f2⟩,⟨f3,f0⟩⟩
    cases b
    simp only [BidoubleCover.mk.injEq]
    exact ⟨h4.mul_left_cancel (f0.trans e0.symm),h1.mul_left_cancel (f1.trans e1.symm),h2.mul_left_cancel (f2.trans e2.symm),h3.mul_left_cancel (f3.trans e3.symm)⟩

end OMA.P_mo_267415

open OMA.P_mo_267415

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_267415.main := by
  intro R _ x y z
  refine ⟨?_,?_,?_⟩
  · refine ⟨?_,?_,?_,E1,E2,E3,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [σ₁,σ₂,σ₃,y₁,y₂,y₃,mkCube]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b hab
      cases a; cases b
      simp [toCube,mkCube] at hab
      simpa [and_assoc,and_left_comm,and_comm] using hab
    · intro a b
      apply qe <;> apply qe <;> apply qe <;> simp [toCube,mkCube] <;> ring
    · simp [toCube,w₁,y₂,y₃,mkCube]
    · simp [toCube,w₂,y₃,y₁,mkCube]
    · simp [toCube,w₃,y₁,y₂,mkCube]
    · simp [w₁]
    · simp [w₂]
    · simp [w₃]
    · simp [w₁,w₂,w₃]
    · simp [w₁,w₂,w₃]
    · simp [w₁,w₂,w₃]
    · intro a u
      apply qe <;> apply qe <;> apply qe <;> simp [oddToCube,toCube,mkCube] <;> ring
    · intro h
      exact ⟨invplus h, invminus h⟩
  · refine ⟨phi,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro u a
      simp [coeff123,oddToCube,toCube,mkCube] <;> ring
    · simp [w₁,w₂,w₃]
    · simp [w₁,w₂,w₃]
    · simp [w₁,w₂,w₃]
    · simp [w₁,w₂,w₃]
    · intro u a
      simp [oddσ₁,barσ₁]
    · intro u a
      simp [oddσ₂,barσ₂]
    · intro u a
      simp [oddσ₃,barσ₃]
    · simp [oddσ₁,oddσ₂,oddσ₃]
    · simp [oddσ₁,oddσ₂,oddσ₃]
    · simp [oddσ₁,oddσ₂,oddσ₃]
    · simp [oddσ₁,oddσ₂,oddσ₃]
    · exact trace_sol
