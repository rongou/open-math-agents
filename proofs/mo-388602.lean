import OMAStatements.S_mo_388602
import Mathlib.Tactic

namespace OMA.Mo388602Helper

open OMA.S_mo_388602

private theorem inv_twice {G : Type*} [Group G] (p x : G) :
    geoInv p (geoInv p x) = x := by
  unfold geoInv
  group

private theorem transv_base {G : Type*} [Group G] (A M : G) :
    cartanTransv A M A = geoInv M A := by
  unfold cartanTransv geoInv
  group

private theorem transv_action {G : Type*} [Group G] (S : SymmetricInvolution G)
    {A M : G} (hA : InSymSpace S A) (hM : InSymSpace S M) (x : G) :
    cartanTransv A M x = symAction S (M * A⁻¹) x := by
  unfold InSymSpace at hA hM
  simp only [cartanTransv, geoInv, symAction, map_mul, map_inv, hA, hM, inv_inv,
    mul_inv_rev, mul_assoc]

private theorem action_mul {G : Type*} [Group G] (S : SymmetricInvolution G)
    (g h x : G) : symAction S g (symAction S h x) = symAction S (g * h) x := by
  simp only [symAction, map_mul, mul_inv_rev, mul_assoc]

private theorem triangle {G : Type*} [Group G] (S : SymmetricInvolution G)
    {A B C L M N : G} (hA : InSymSpace S A) (hB : InSymSpace S B) (hC : InSymSpace S C)
    (hL : InSymSpace S L) (hM : InSymSpace S M) (hN : InSymSpace S N) (x : G) :
    cartanTransv C N (cartanTransv B M (cartanTransv A L x)) =
      symAction S ((N * C⁻¹) * (M * B⁻¹) * (L * A⁻¹)) x := by
  simp only [transv_action S hA hL, transv_action S hB hM, transv_action S hC hN,
    action_mul, mul_assoc]

private theorem part1 : Part1 := by
  intro G _ S
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x hp hx
    refine ⟨?_, ?_, inv_twice p x, ?_⟩
    · unfold InSymSpace at hp hx ⊢
      simp only [geoInv, map_mul, map_inv, hp, hx, inv_inv, mul_inv_rev, mul_assoc]
    · unfold geoInv
      group
    · intro q _
      unfold geoInv
      group
  · intro A B M hA hM h
    exact ⟨(transv_base A M).trans h, transv_action S hA hM⟩
  · intro A B C L M N hA hB hC hL hM hN h₁ h₂ h₃
    let k := (N * C⁻¹) * (M * B⁻¹) * (L * A⁻¹)
    have hc : ∀ x, cartanTransv C N (cartanTransv B M (cartanTransv A L x)) =
        symAction S k x := triangle S hA hB hC hL hM hN
    have hf : symAction S k A = A := by
      rw [← hc A, transv_base, h₁, transv_base, h₂, transv_base, h₃]
    refine ⟨hc, hf, ?_⟩
    intro h
    have hk : S.sigma k = k := by
      rw [h] at hf
      exact (mul_inv_eq_one.mp (by simpa only [symAction, mul_one] using hf)).symm
    exact ⟨hk, fun x => by rw [symAction, hk]⟩
  · intro u v w hu hv hw hrel
    dsimp only
    unfold InSymSpace at hu hv hw
    let p := u * u
    let q := v * v
    let M := u * w * u
    let k := v⁻¹ * u * w
    have h₀ : InSymSpace S (1 : G) := by simp [InSymSpace]
    have hp : InSymSpace S p := by simp only [p, InSymSpace, map_mul, hu, mul_inv_rev]
    have hq : InSymSpace S q := by simp only [q, InSymSpace, map_mul, hv, mul_inv_rev]
    have hM : InSymSpace S M := by
      simp only [M, InSymSpace, map_mul, hu, hw, mul_inv_rev, mul_assoc]
    have h₁ : geoInv u 1 = p := by simp [p, geoInv]
    have h₂ : geoInv M p = q := by
      calc
        geoInv M p = u * (w * w) * u := by unfold geoInv M p; group
        _ = q := hrel
    have h₃ : geoInv v q = 1 := by unfold geoInv q; group
    have hk : S.sigma k = k := by
      calc
        S.sigma k = v * u⁻¹ * w⁻¹ := by
          simp only [k, map_mul, map_inv, hv, hu, hw, inv_inv]
        _ = v⁻¹ * (v * v) * u⁻¹ * w⁻¹ := by group
        _ = v⁻¹ * (u * (w * w) * u) * u⁻¹ * w⁻¹ := by rw [hrel]
        _ = k := by unfold k; group
    have hf : (v * q⁻¹) * (M * p⁻¹) * (u * (1 : G)⁻¹) = k := by
      unfold q M p k
      group
    have hr : (u * p⁻¹) * (M * q⁻¹) * v = k⁻¹ := by
      unfold p M q k
      rw [← hrel]
      group
    refine ⟨hp, hq, hM, h₁, h₂, h₃, hk, ?_, ?_, ?_, hr, ?_⟩
    · change ∀ x, cartanTransv q v (cartanTransv p M (cartanTransv 1 u x)) = k * x * k⁻¹
      intro x
      rw [triangle S h₀ hp hq hu hM hv, hf, symAction, hk]
    · intro _ hwuv
      rw [hwuv]
      group
    · change geoInv M q = p
      rw [← h₂, inv_twice]
    · change ∀ x, cartanTransv p u (cartanTransv q M (cartanTransv 1 v x)) = k⁻¹ * x * k
      intro x
      rw [triangle S h₀ hq hp hv hM hu, inv_one, mul_one, hr, symAction, map_inv, hk, inv_inv]

private theorem dot_comm : ∀ (m : Nat) (u v : Fin m → Rat), vecDot m u v = vecDot m v u
  | 0, _, _ => rfl
  | m + 1, u, v => by simp only [vecDot, dot_comm m, mul_comm]

private theorem dot_add : ∀ (m : Nat) (u v w : Fin m → Rat),
    vecDot m (fun i => u i + v i) w = vecDot m u w + vecDot m v w
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, u, v, w => by simp only [vecDot, dot_add m]; ring

private theorem dot_sub : ∀ (m : Nat) (u v w : Fin m → Rat),
    vecDot m (fun i => u i - v i) w = vecDot m u w - vecDot m v w
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, u, v, w => by simp only [vecDot, dot_sub m]; ring

private theorem dot_scale : ∀ (m : Nat) (t : Rat) (u v : Fin m → Rat),
    vecDot m (fun i => t * u i) v = t * vecDot m u v
  | 0, _, _, _ => by simp [vecDot]
  | m + 1, t, u, v => by simp only [vecDot, dot_scale m]; ring

private theorem dot_add_right (m : Nat) (u v w : Fin m → Rat) :
    vecDot m u (fun i => v i + w i) = vecDot m u v + vecDot m u w := by
  rw [dot_comm, dot_add, dot_comm m v u, dot_comm m w u]

private theorem dot_sub_right (m : Nat) (u v w : Fin m → Rat) :
    vecDot m u (fun i => v i - w i) = vecDot m u v - vecDot m u w := by
  rw [dot_comm, dot_sub, dot_comm m v u, dot_comm m w u]

private theorem dot_scale_right (m : Nat) (t : Rat) (u v : Fin m → Rat) :
    vecDot m u (fun i => t * v i) = t * vecDot m u v := by
  rw [dot_comm, dot_scale, dot_comm m v u]

private theorem reflection_orth (m : Nat) (U X Y : Fin m → Rat) (t : Rat)
    (ht : t * vecDot m U U = 2) :
    vecDot m (fun i => (t * vecDot m U X) * U i - X i)
      (fun i => (t * vecDot m U Y) * U i - Y i) = vecDot m X Y := by
  simp only [dot_sub, dot_sub_right, dot_scale, dot_scale_right, dot_comm m X U]
  linear_combination t * vecDot m U X * vecDot m U Y * ht

private theorem midpoint_comp (m : Nat) (A B Z : Fin m → Rat)
    (hA : vecDot m A A = 1) (hAB : 1 + vecDot m A B ≠ 0) :
    sphereMidInv m A B (sphereInv m A Z) = sphereTransv m A B Z := by
  funext i
  unfold sphereMidInv sphereInv sphereTransv
  simp only [dot_sub_right, dot_scale_right]
  have h : vecDot m (fun j => A j + B j) A = 1 + vecDot m A B := by
    rw [dot_add, hA, dot_comm m B A]
  rw [h]
  field_simp
  ring

private theorem transv_orth (m : Nat) (A B X Y : Fin m → Rat)
    (hA : vecDot m A A = 1) (hB : vecDot m B B = 1) (hAB : 1 + vecDot m A B ≠ 0) :
    vecDot m (sphereTransv m A B X) (sphereTransv m A B Y) = vecDot m X Y := by
  let U : Fin m → Rat := fun i => A i + B i
  have hU : vecDot m U U = 2 * (1 + vecDot m A B) := by
    simp only [U, dot_add, dot_add_right, hA, hB, dot_comm m B A]
    ring
  have hmid : ∀ P Q, vecDot m (sphereMidInv m A B P) (sphereMidInv m A B Q) = vecDot m P Q := by
    intro P Q
    have ht : (1 / (1 + vecDot m A B)) * vecDot m U U = 2 := by
      rw [hU]
      field_simp
    unfold sphereMidInv
    simpa only [U, one_div, div_eq_inv_mul, mul_one] using reflection_orth m U P Q _ ht
  rw [← midpoint_comp m A B X hA hAB, ← midpoint_comp m A B Y hA hAB, hmid]
  exact reflection_orth m A X Y 2 (by rw [hA, mul_one])

private theorem transv_self (m : Nat) (A B : Fin m → Rat)
    (hA : vecDot m A A = 1) (hAB : 1 + vecDot m A B ≠ 0) :
    sphereTransv m A B A = B := by
  funext i
  simp only [sphereTransv, dot_add, hA, dot_comm m B A, div_self hAB]
  ring

private theorem transv_perp (m : Nat) (A B V : Fin m → Rat)
    (hAV : vecDot m A V = 0) (hBV : vecDot m B V = 0) : sphereTransv m A B V = V := by
  funext i
  simp [sphereTransv, dot_add, hAV, hBV]

private def step (a x y pA pB qA qB : Rat) (z : Rat × Rat) : Rat × Rat :=
  let d := pA * qA + (pA * qB + pB * qA) * a + pB * qB
  let x' := x + z.1 + z.2 * a
  let y' := y + z.1 * a + z.2
  let D := pA * x' + pB * y'
  let E := ((pA + qA) * x' + (pB + qB) * y') / (1 + d)
  (z.1 + 2 * D * qA - E * (pA + qA), z.2 + 2 * D * qB - E * (pB + qB))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private theorem step_hol (a x y α β : Rat)
    (h1 : 1 + a ≠ 0) (h2 : 1 + (α * a + β) ≠ 0) (h3 : 1 + (α + β * a) ≠ 0)
    (hrel : α ^ 2 + 2 * α * β * a + β ^ 2 - 1 = 0) :
    step a x y α β 1 0 (step a x y 0 1 α β (step a x y 1 0 0 1 (0, 0))) = (0, 0) := by
  simp only [step]
  have h2' : 1 + a * α + β ≠ 0 := by
    simpa only [add_assoc, mul_comm a α] using h2
  have h3' : 1 + a * β + α ≠ 0 := by
    simpa only [add_assoc, add_comm α (β * a), mul_comm a β] using h3
  apply Prod.ext <;> simp only [zero_mul, mul_zero, one_mul, mul_one, add_zero, zero_add] <;> ring_nf
  · field_simp (disch := assumption)
    linear_combination
      (2 * a ^ 2 * α * β * y + 2 * a ^ 2 * β ^ 2 * x + 2 * a ^ 2 * β * x + a ^ 2 * x +
       a * α ^ 2 * y + a * α * β * x + 2 * a * α * β * y + a * α * x + a * α * y +
       2 * a * β ^ 2 * x + 3 * a * β * x + a * x - a * y + α ^ 2 * y + α * β * x +
       α * x + α * y + β * x + x) * hrel
  · field_simp (disch := assumption)
    linear_combination
      (-a * α * β * y - a * β ^ 2 * x - a * β * x - a * x - α * β * y - β ^ 2 * x - β * x + y) * hrel

private theorem transv_coeffs (m : Nat) (A B Z P Q W : Fin m → Rat)
    (hA : vecDot m A A = 1) (hB : vecDot m B B = 1)
    (pA pB qA qB : Rat) (z : Rat × Rat)
    (hP : P = fun i => pA * A i + pB * B i)
    (hQ : Q = fun i => qA * A i + qB * B i)
    (hW : W = fun i => Z i + z.1 * A i + z.2 * B i) :
    let r := step (vecDot m A B) (vecDot m A Z) (vecDot m B Z) pA pB qA qB z
    sphereTransv m P Q W = fun i => Z i + r.1 * A i + r.2 * B i := by
  subst P
  subst Q
  subst W
  funext i
  simp only [sphereTransv, step, dot_add, dot_scale, dot_add_right, dot_scale_right,
    hA, hB, dot_comm m B A, mul_one]
  ring_nf

private theorem hol_coplanar (m : Nat) (A B C Z : Fin m → Rat)
    (hA : vecDot m A A = 1) (hB : vecDot m B B = 1) (hC : vecDot m C C = 1)
    (hAB : 1 + vecDot m A B ≠ 0) (hBC : 1 + vecDot m B C ≠ 0) (hCA : 1 + vecDot m C A ≠ 0)
    (α β : Rat) (h : ∀ i, C i = α * A i + β * B i) : sphereHol m A B C Z = Z := by
  have eA : A = fun i => 1 * A i + 0 * B i := by simp
  have eB : B = fun i => 0 * A i + 1 * B i := by simp
  have eC : C = fun i => α * A i + β * B i := funext h
  have eZ : Z = fun i => Z i + (0 : Rat) * A i + (0 : Rat) * B i := by simp
  have h2 : 1 + (α * vecDot m A B + β) ≠ 0 := by
    simpa only [eC, dot_add_right, dot_scale_right, dot_comm m B A, hB, mul_one] using hBC
  have h3 : 1 + (α + β * vecDot m A B) ≠ 0 := by
    simpa only [eC, dot_add, dot_scale, dot_comm m B A, hA, mul_one] using hCA
  have hrel : α ^ 2 + 2 * α * β * vecDot m A B + β ^ 2 - 1 = 0 := by
    simp only [eC, dot_add, dot_scale, dot_add_right, dot_scale_right, hA, hB, dot_comm m B A] at hC
    linear_combination hC
  have s1 := transv_coeffs m A B Z A B Z hA hB 1 0 0 1 (0, 0) eA eB eZ
  have s2 := transv_coeffs m A B Z B C _ hA hB 0 1 α β _ eB eC s1
  have s3 := transv_coeffs m A B Z C A _ hA hB α β 1 0 _ eC eA s2
  rw [sphereHol, s3, step_hol _ _ _ _ _ hAB h2 h3 hrel]
  simp

private theorem dot3 (u v : Fin 3 → Rat) :
    vecDot 3 u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp only [vecDot, zero_add]
  rfl

private theorem hol_cs (c s : Rat) (hcs : c * c + s * s = 1) (hc : 1 + c ≠ 0) :
    sphereHol 3 e1Vec e2Vec (csVec c s) e1Vec = e1Vec ∧
    sphereHol 3 e1Vec e2Vec (csVec c s) e2Vec = (fun i => c * e2Vec i + s * e3Vec i) ∧
    sphereHol 3 e1Vec e2Vec (csVec c s) e3Vec = (fun i => -s * e2Vec i + c * e3Vec i) := by
  have h1 : sphereTransv 3 e1Vec e2Vec e1Vec = e2Vec := by
    funext i
    fin_cases i <;> norm_num [sphereTransv, dot3, e1Vec, e2Vec]
  have h2 : sphereTransv 3 e2Vec (csVec c s) e2Vec = csVec c s := by
    apply transv_self
    · norm_num [dot3, e2Vec]
    · simpa [dot3, e2Vec, csVec] using hc
  have h3 : sphereTransv 3 (csVec c s) e1Vec (csVec c s) = e1Vec := by
    apply transv_self
    · simpa [dot3, csVec] using hcs
    · norm_num [dot3, e1Vec, csVec]
  have h4 : sphereTransv 3 e1Vec e2Vec e2Vec = fun i => -e1Vec i := by
    funext i
    fin_cases i <;> simp [sphereTransv, dot3, e1Vec, e2Vec]
  have h5 : sphereTransv 3 e2Vec (csVec c s) (fun i => -e1Vec i) = fun i => -e1Vec i := by
    apply transv_perp <;> simp [dot3, e1Vec, e2Vec, csVec]
  have h6 : sphereTransv 3 (csVec c s) e1Vec (fun i => -e1Vec i) = csVec c s := by
    funext i
    fin_cases i <;> simp [sphereTransv, dot3, e1Vec, csVec]
  have h7 : sphereTransv 3 e1Vec e2Vec e3Vec = e3Vec := by
    apply transv_perp <;> simp [dot3, e1Vec, e2Vec, e3Vec]
  let V : Fin 3 → Rat := fun i => -s * e2Vec i + c * e3Vec i
  have h8 : sphereTransv 3 e2Vec (csVec c s) e3Vec = V := by
    funext i
    fin_cases i <;> simp [V, sphereTransv, dot3, e2Vec, e3Vec, csVec]
    all_goals field_simp
    all_goals linear_combination -hcs
  have h9 : sphereTransv 3 (csVec c s) e1Vec V = V := by
    apply transv_perp
    · simp [V, dot3, e2Vec, e3Vec, csVec]
      ring
    · simp [V, dot3, e1Vec, e2Vec, e3Vec]
  refine ⟨?_, ?_, ?_⟩
  · simp only [sphereHol, h1, h2, h3]
  · simp only [sphereHol, h4, h5, h6]
    funext i
    fin_cases i <;> simp [e2Vec, e3Vec, csVec]
  · simp only [sphereHol, h7, h8, h9, V]

private theorem part2 : Part2 := by
  refine ⟨?_, ?_, hol_cs⟩
  · intro m A B hA hB hAB
    exact ⟨fun Z => midpoint_comp m A B Z hA hAB,
      fun X Y => transv_orth m A B X Y hA hB hAB,
      transv_self m A B hA hAB, fun V => transv_perp m A B V⟩
  · intro m A B C hA hB hC hAB hBC hCA
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [sphereHol, transv_self m A B hA hAB, transv_self m B C hB hBC,
        transv_self m C A hC hCA]
    · intro X Y
      simp only [sphereHol, transv_orth m C A _ _ hC hA hCA,
        transv_orth m B C _ _ hB hC hBC, transv_orth m A B _ _ hA hB hAB]
    · intro V hAV hBV hCV
      simp only [sphereHol, transv_perp m A B V hAV hBV, transv_perp m B C V hBV hCV,
        transv_perp m C A V hCV hAV]
    · intro α β h Z
      exact hol_coplanar m A B C Z hA hB hC hAB hBC hCA α β h

private def mInv (X : Mat2) : Mat2 :=
  let t := (m2Det X)⁻¹
  ⟨X.d * t, -X.b * t, -X.c * t, X.a * t⟩

private theorem det_one : m2Det m2One = 1 := by norm_num [m2Det, m2One]

private theorem det_mul (X Y : Mat2) : m2Det (m2Mul X Y) = m2Det X * m2Det Y := by
  simp only [m2Det, m2Mul]
  ring

private theorem det_inv (X : Mat2) (hX : m2Det X ≠ 0) : m2Det (mInv X) = (m2Det X)⁻¹ := by
  calc
    m2Det (mInv X) = (m2Det X * (m2Det X)⁻¹) * (m2Det X)⁻¹ := by
      simp only [m2Det, mInv]
      ring
    _ = _ := by rw [mul_inv_cancel₀ hX, one_mul]

private theorem det_T (X : Mat2) : m2Det (m2T X) = m2Det X := by
  simp only [m2Det, m2T]
  ring

private theorem mat_assoc (X Y Z : Mat2) : m2Mul (m2Mul X Y) Z = m2Mul X (m2Mul Y Z) := by
  simp only [m2Mul]
  congr 1 <;> ring

private theorem mat_one_mul (X : Mat2) : m2Mul m2One X = X := by
  cases X
  simp [m2Mul, m2One]

private theorem mat_mul_one (X : Mat2) : m2Mul X m2One = X := by
  cases X
  simp [m2Mul, m2One]

private theorem mat_inv_mul (X : Mat2) (hX : m2Det X ≠ 0) : m2Mul (mInv X) X = m2One := by
  have h : m2Det X * (m2Det X)⁻¹ = 1 := mul_inv_cancel₀ hX
  calc
    m2Mul (mInv X) X = ⟨m2Det X * (m2Det X)⁻¹, 0, 0, m2Det X * (m2Det X)⁻¹⟩ := by
      simp only [m2Mul, mInv, m2Det]
      congr 1 <;> ring
    _ = m2One := by rw [h]; rfl

private theorem mat_T_mul (X Y : Mat2) : m2T (m2Mul X Y) = m2Mul (m2T Y) (m2T X) := by
  simp only [m2T, m2Mul]
  congr 1 <;> ring

private theorem mat_T_inv (X : Mat2) : m2T (mInv X) = mInv (m2T X) := by
  simp only [mInv, det_T]
  rfl

private instance gl2Group : Group GL2Rat where
  mul X Y := ⟨m2Mul X.val Y.val, by rw [det_mul]; exact mul_ne_zero X.prop Y.prop⟩
  one := ⟨m2One, by rw [det_one]; exact one_ne_zero⟩
  inv X := ⟨mInv X.val, by rw [det_inv X.val X.prop]; exact inv_ne_zero X.prop⟩
  mul_assoc X Y Z := Subtype.ext (mat_assoc X.val Y.val Z.val)
  one_mul X := Subtype.ext (mat_one_mul X.val)
  mul_one X := Subtype.ext (mat_mul_one X.val)
  inv_mul_cancel X := Subtype.ext (mat_inv_mul X.val X.prop)

private def transp (X : GL2Rat) : GL2Rat :=
  ⟨m2T X.val, by rw [det_T]; exact X.prop⟩

private theorem transp_mul (X Y : GL2Rat) : transp (X * Y) = transp Y * transp X :=
  Subtype.ext (mat_T_mul X.val Y.val)

private theorem transp_twice (X : GL2Rat) : transp (transp X) = X := by
  apply Subtype.ext
  cases X with
  | mk X _ => cases X; rfl

private theorem transp_inv (X : GL2Rat) : transp X⁻¹ = (transp X)⁻¹ :=
  Subtype.ext (mat_T_inv X.val)

private def cartan : SymmetricInvolution GL2Rat where
  sigma :=
    { toFun := fun X => (transp X)⁻¹
      map_one' := by
        change (transp 1)⁻¹ = (1 : GL2Rat)
        rw [show transp 1 = (1 : GL2Rat) from Subtype.ext rfl, inv_one]
      map_mul' := fun X Y => by
        rw [transp_mul, mul_inv_rev] }
  invol X := by
    change (transp ((transp X)⁻¹))⁻¹ = X
    rw [transp_inv, transp_twice, inv_inv]

private theorem part3 : Part3 := by
  refine ⟨gl2Group, cartan, fun _ _ => rfl, rfl, ?_, ?_⟩
  · intro X
    exact congrArg Subtype.val (mul_inv_cancel (transp X))
  · let u : GL2Rat := ⟨⟨1, 0, 0, 5⟩, by norm_num [m2Det]⟩
    let w : GL2Rat := ⟨⟨85, 34, 34, 34⟩, by norm_num [m2Det]⟩
    let v : GL2Rat := ⟨⟨59, 70, 70, 230⟩, by norm_num [m2Det]⟩
    have hu : InSymSpace cartan u := rfl
    have hv : InSymSpace cartan v := rfl
    have hw : InSymSpace cartan w := rfl
    have hrel : u * (w * w) * u = v * v := by
      apply Subtype.ext
      change m2Mul (m2Mul u.val (m2Mul w.val w.val)) u.val = m2Mul v.val v.val
      norm_num [u, w, v, m2Mul]
    let k := v⁻¹ * u * w
    have hk : k.val = ⟨15 / 17, -8 / 17, 8 / 17, 15 / 17⟩ := by
      change m2Mul (m2Mul (mInv v.val) u.val) w.val = _
      norm_num [u, v, w, m2Mul, mInv, m2Det]
    have horth : m2Mul (m2T k.val) k.val = m2One := by
      rw [hk]
      norm_num [m2Mul, m2T, m2One]
    have hfix : cartan.sigma k = k := inv_eq_of_mul_eq_one_right (Subtype.ext horth)
    have hne : k ≠ 1 := by
      intro h
      have ha := congrArg (fun x : GL2Rat => x.val.a) h
      change k.val.a = 1 at ha
      rw [hk] at ha
      norm_num at ha
    refine ⟨u, v, w, hu, hv, hw, ?_, ?_, ?_, ?_, ?_, ?_, hrel, hfix, hne, horth, ?_⟩
    · norm_num [u, m2Tr]
    · norm_num [u, m2Det]
    · norm_num [v, m2Tr]
    · norm_num [v, m2Det]
    · norm_num [w, m2Tr]
    · norm_num [w, m2Det]
    · change m2Det k.val = 1
      rw [hk]
      norm_num [m2Det]

end OMA.Mo388602Helper

theorem OMA.solution : type_of% @OMA.S_mo_388602.main :=
  ⟨OMA.Mo388602Helper.part1, OMA.Mo388602Helper.part2, OMA.Mo388602Helper.part3⟩
