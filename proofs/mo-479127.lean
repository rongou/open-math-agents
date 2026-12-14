import OMAStatements.S_mo_479127

namespace OMA479
open OMA.S_mo_479127

abbrev co := OMA.S_mo_479127.comm
def a (u : G) : K := u.left.toAdd.1
def b (u : G) : K := u.left.toAdd.2
def s (u : G) : K := u.right.1
def k (u : G) : K := u.right.2.toAdd

def shift (x y : K) : G := ⟨Multiplicative.ofAdd (x,y), 1⟩

@[simp] lemma a_shift (x y : K) : a (shift x y) = x := rfl
@[simp] lemma b_shift (x y : K) : b (shift x y) = y := rfl
@[simp] lemma s_shift (x y : K) : s (shift x y) = 1 := rfl
@[simp] lemma k_shift (x y : K) : k (shift x y) = 0 := rfl
@[simp] lemma right_shift (x y : K) : (shift x y).right = 1 := rfl
lemma s_ne (u : G) : s u ≠ 0 := Units.ne_zero _

lemma coords_inj {u v : G} (ha : a u = a v) (hb : b u = b v) (hc : u.right = v.right) : u = v :=
  SemidirectProduct.ext (Prod.ext ha hb) hc

lemma a_mul (u v : G) : a (u*v) = a u + s u * a v := rfl
lemma b_mul (u v : G) : b (u*v) = b u + s u * (b v + k u * a v) := rfl

lemma comm_coords (u v : G) : co u v = shift (a (u*v) - a (v*u)) (b (u*v) - b (v*u)) := by
  apply mul_right_cancel (b := v*u)
  trans u*v
  · change (u*v*u⁻¹*v⁻¹) * (v*u) = u*v
    group
  · apply coords_inj
    · simp [a_mul]
    · simp [b_mul]
    · simp [mul_comm u.right v.right]

lemma conj_coords (u v : G) (h : v.right = 1) : u*v*u⁻¹ =
    shift (s u * a v) (s u * (b v + k u * a v)) := by
  apply mul_right_cancel (b := u)
  rw [inv_mul_cancel_right]
  apply coords_inj
  · simp [a_mul, add_comm]
  · simp [b_mul, add_comm]
  · simp [h]

lemma inv_coords (v : G) (h : v.right = 1) : v⁻¹ = shift (-a v) (-b v) := by
  apply mul_right_cancel (b := v)
  rw [inv_mul_cancel]
  symm
  apply coords_inj
  · simp [a_mul, show a (1 : G) = 0 from rfl]
  · simp [b_mul, show b (1 : G) = 0 from rfl]
  · simp [h]

def proj : G →* G where
  toFun u := ⟨Multiplicative.ofAdd (a u,0), (u.right.1,1)⟩
  map_one' := rfl
  map_mul' u v := by
    apply coords_inj
    · rfl
    · change 0 = 0 + s u * (0 + 0 * a v)
      simp
    · change (u.right.1 * v.right.1, (1 : Multiplicative K)) = (u.right.1 * v.right.1, 1*1)
      rw [one_mul]

abbrev M := Matrix (Fin 4) (Fin 4) K

def ja : M := !![0,1,0,0; -1,0,0,0; 0,0,0,0; 0,0,0,0]
def jb : M := !![0,0,0,-1; 0,0,-1,0; 0,1,0,0; 1,0,0,0]
def feat (u : G) : Fin 4 → K := ![a u, 1 - s u, b u, s u * k u]
def leftM (U : Fin 4 → G) : M := Matrix.of (fun i j => feat (U i) j)
def rightM (V : Fin 4 → G) : M := Matrix.of (fun i j => feat (V j) i)
def grid (f : G → K) (U V : Fin 4 → G) : M := Matrix.of (fun i j => f (co (U i) (V j)))

lemma matrix_coords (U V : Fin 4 → G) (i j : Fin 4) :
    (leftM U*ja*rightM V) i j = grid a U V i j ∧
    (leftM U*jb*rightM V) i j = grid b U V i j := by
  simp only [grid, Matrix.of_apply, comm_coords, a_shift, b_shift, Matrix.mul_apply,
    Fin.sum_univ_four, leftM, rightM, feat, ja, jb, a_mul, b_mul]
  constructor <;> simp <;> ring

lemma det_pattern (A : M) (h00 : A 0 0 = 0) (h02 : A 0 2 = 0) (h03 : A 0 3 = 0)
    (h12 : A 1 2 = 0) (h13 : A 1 3 = 0) (h22 : A 2 2 = 0)
    (h01 : A 0 1 ≠ 0) (h10 : A 1 0 ≠ 0) (h23 : A 2 3 ≠ 0) (h32 : A 3 2 ≠ 0) : A.det ≠ 0 := by
  have he := Matrix.det_succ_row_zero A
  rw [Fin.sum_univ_four] at he
  change A.det = 1 * A 0 0 * _ + (-1) * A 0 1 * _ + 1 * A 0 2 * _ + (-1) * A 0 3 * _ at he
  simp only [h00,h02,h03,mul_zero,zero_mul,zero_add,add_zero] at he
  rw [Matrix.det_fin_three] at he
  change A.det = -1 * A 0 1 *
    (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
    A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) at he
  simp [he, h12,h13,h22, h01,h10,h23,h32]

lemma ja_det : ja.det = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (i := 2)
  intro j
  fin_cases j <;> rfl

lemma left_right (L R : M) (hb : (L*jb*R).det ≠ 0) (ha : L*ja*R = 0) : False := by
  rw [Matrix.det_mul, Matrix.det_mul] at hb
  have hL : IsUnit L.det := isUnit_iff_ne_zero.mpr (by intro h; simp [h] at hb)
  have hR : IsUnit R.det := isUnit_iff_ne_zero.mpr (by intro h; simp [h] at hb)
  have hh : L⁻¹ * (L*ja*R) * R⁻¹ = 0 := by simp [ha]
  have he : L⁻¹ * (L*ja*R) * R⁻¹ = ja := calc
    _ = (L⁻¹ * L) * ja * (R * R⁻¹) := by simp only [mul_assoc]
    _ = ja := by rw [Matrix.nonsing_inv_mul _ hL, Matrix.mul_nonsing_inv _ hR, one_mul, mul_one]
  have h : (1 : K) = 0 := congrArg (fun A : M => A 0 1) (he.symm.trans hh)
  exact one_ne_zero h

set_option maxHeartbeats 1000000 in
lemma impossible (r11 t11 r12 t12 r21 t21 r22 t22 z : G) (hz : z ≠ 1)
    (h : Relations r11 t11 r12 t12 r21 t21 r22 t22 z) : False := by
  rcases h with ⟨R1,R2,R3,R4,_,R6,R7,R8,R9,_,T1,T2,T3,T4,_,T6,T7,T8,T9,_⟩
  let U : Fin 4 → G := ![r11,t11,r12,t12]
  let Vv : Fin 4 → G := ![r21,t21,r22,t22]
  have fa : leftM U * ja * rightM Vv = grid a U Vv :=
    Matrix.ext (fun i j => (matrix_coords U Vv i j).1)
  have fb : leftM U * jb * rightM Vv = grid b U Vv :=
    Matrix.ext (fun i j => (matrix_coords U Vv i j).2)
  have hk' := congrArg SemidirectProduct.right ((comm_coords r11 t21).symm.trans R4)
  change 1 = z.right⁻¹ at hk'
  have hk : z.right = 1 := inv_eq_one.mp hk'.symm
  have hi := inv_coords z hk
  have hc (v : G) : v⁻¹*z*v =
      shift (s v⁻¹ * a z) (s v⁻¹ * (b z + k v⁻¹ * a z)) := by
    simpa only [inv_inv] using conj_coords v⁻¹ z hk
  have det_nz (f : G → K) (h0 : f 1 = 0) (h1 : f z⁻¹ ≠ 0)
      (h2 : ∀ v : G, f (v⁻¹*z*v) ≠ 0) : (grid f U Vv).det ≠ 0 := by
    apply det_pattern <;> simp [grid,U,Vv,R1,R2,R3,R4,R6,R8,T1,T2,T3,T6,h0,h1,h2]
  have ha : a z = 0 := by
    by_contra hn
    have h := det_nz a rfl (by simpa [hi] using hn) (by
      intro v
      rw [hc]
      exact mul_ne_zero (s_ne _) hn)
    rw [← fa, Matrix.det_mul, Matrix.det_mul, ja_det, mul_zero, zero_mul] at h
    exact h rfl
  have hb : b z ≠ 0 := by
    intro h
    exact hz (coords_inj ha h hk)
  have hp : proj z = 1 := by
    change (⟨Multiplicative.ofAdd (a z,0), (z.right.1,1)⟩ : G) = 1
    rw [ha, hk]
    rfl
  have hzgrid : grid a U Vv = 0 := by
    apply Matrix.ext
    intro i j
    change a (co (U i) (Vv j)) = 0
    have hj : proj (co (U i) (Vv j)) = 1 := by
      fin_cases i <;> fin_cases j <;>
        simp [U,Vv,R1,R2,R3,R4,R6,R7,R8,R9,T1,T2,T3,T4,T6,T7,T8,T9,
          map_mul,map_inv,hp,mul_assoc, OMA.S_mo_479127.comm]
    exact congrArg a hj
  apply left_right (leftM U) (rightM Vv)
  · rw [fb]
    apply det_nz b rfl (by simpa [hi] using hb)
    intro v
    rw [hc]
    change s v⁻¹ * (b z + k v⁻¹ * a z) ≠ 0
    simpa [ha] using mul_ne_zero (s_ne v⁻¹) hb
  · exact fa.trans hzgrid
end OMA479

theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z _ _ _ _ _ _ _ _ hz h
  exact OMA479.impossible r11 t11 r12 t12 r21 t21 r22 t22 z hz h