import OMAStatements.S_mo_255721

/- Crux: For every type k with Field k and CharZero k, every n : ℕ, and every
T : EllOverlap k →ₗ[k] EllOverlap k, suppose IsDiffOp k (EllOverlap k) n T.
If for every f : EllOverlap k in ellChart0 k, T f belongs to ellChart0 k, and
for every f : EllOverlap k in ellBundleE1 k, T f belongs to ellChart1 k, then
T = 0. A nonzero highest-order commutator would yield a section with a pole
at infinity after multiplication by the transition function. -/

open OMA.S_mo_255721

namespace DiffProof

section General

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {J K H : Type} [AddCommGroup J] [Module k J] [Module A J] [IsScalarTower k A J]
  [AddCommGroup K] [Module k K] [Module A K] [IsScalarTower k A K]
  [AddCommGroup H] [Module k H] [Module A H] [IsScalarTower k A H]



lemma comm_apply (a : A) (T : J →ₗ[k] K) (z : J) : diffOpCommutator k A a T z = T (a • z) - a • T z := rfl

lemma comm_add (a : A) (T U : J →ₗ[k] K) : diffOpCommutator k A a (T + U) = diffOpCommutator k A a T + diffOpCommutator k A a U := by
  ext z
  simp only [comm_apply, LinearMap.add_apply, smul_add]
  abel

lemma comm_neg (a : A) (T : J →ₗ[k] K) : diffOpCommutator k A a (-T) = -diffOpCommutator k A a T := by
  ext z
  simp only [comm_apply, LinearMap.neg_apply, smul_neg]
  abel

lemma comm_zero (a : A) : diffOpCommutator k A a (0 : J →ₗ[k] K) = 0 := by
  ext z
  simp [comm_apply]

lemma comm_comp (a : A) (T : K →ₗ[k] H) (U : J →ₗ[k] K) :
    diffOpCommutator k A a (T.comp U) = (diffOpCommutator k A a T).comp U + T.comp (diffOpCommutator k A a U) := by
  ext z
  simp only [comm_apply, LinearMap.comp_apply, LinearMap.add_apply, map_sub]
  abel

lemma ord_zero_iff (T : J →ₗ[k] K) : IsDiffOp k A 0 T ↔ ∀ a : A, diffOpCommutator k A a T = 0 := by
  simp only [IsDiffOp, LinearMap.ext_iff, comm_apply, LinearMap.zero_apply, sub_eq_zero]

lemma zero_order (n : ℕ) : IsDiffOp k A n (0 : J →ₗ[k] K) := by
  induction n with
  | zero => simp [IsDiffOp]
  | succ n ih => simpa only [IsDiffOp, comm_zero] using fun _ : A => ih

lemma add_order {n : ℕ} {T U : J →ₗ[k] K} (hT : IsDiffOp k A n T) (hU : IsDiffOp k A n U) : IsDiffOp k A n (T + U) := by
  induction n generalizing T U with
  | zero =>
    intro a z
    exact (congrArg₂ (· + ·) (hT a z) (hU a z)).trans (smul_add a _ _).symm
  | succ n ih =>
    intro a
    rw [comm_add]
    exact ih (hT a) (hU a)

lemma neg_order {n : ℕ} {T : J →ₗ[k] K} (hT : IsDiffOp k A n T) : IsDiffOp k A n (-T) := by
  induction n generalizing T with
  | zero => intro a z; simp [hT a z]
  | succ n ih =>
    intro a
    rw [comm_neg]
    exact ih (hT a)

lemma order_succ {n : ℕ} {T : J →ₗ[k] K} (hT : IsDiffOp k A n T) : IsDiffOp k A (n + 1) T := by
  induction n generalizing T with
  | zero =>
    intro a
    rw [(ord_zero_iff T).mp hT a]
    exact zero_order 0
  | succ n ih =>
    intro a
    exact ih (hT a)

lemma order_le {n m : ℕ} {T : J →ₗ[k] K} (h : n ≤ m) (hT : IsDiffOp k A n T) : IsDiffOp k A m T := by
  induction m, h using Nat.le_induction with
  | base => exact hT
  | succ _ _ ih => exact order_succ ih

lemma order_comp {n m : ℕ} {T : K →ₗ[k] H} {U : J →ₗ[k] K}
    (hT : IsDiffOp k A n T) (hU : IsDiffOp k A m U) : IsDiffOp k A (n + m) (T.comp U) := by
  cases n with
  | zero =>
    induction m generalizing U with
    | zero => intro a z; simp [hU a z, hT a (U z)]
    | succ m ih =>
      intro a
      rw [comm_comp, (ord_zero_iff T).mp hT a, LinearMap.zero_comp, zero_add]
      exact ih (hU a)
  | succ n =>
    induction m generalizing U with
    | zero =>
      intro a
      rw [comm_comp, (ord_zero_iff U).mp hU a, LinearMap.comp_zero, add_zero]
      exact order_comp (hT a) hU
    | succ m ih =>
      intro a
      rw [comm_comp]
      apply add_order
      · exact order_le (by change _ ≤ (n + 1) + m; omega) (order_comp (hT a) hU)
      · exact order_le (by change _ ≤ (n + 1) + m; omega) (ih (hU a))
termination_by (n, m)

end General

section RingEnd

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

abbrev Ops (k A : Type) [Field k] [CommRing A] [Algebra k A] := A →ₗ[k] A

def comm (a : A) : Module.End A (Ops k A) where
  toFun := diffOpCommutator k A a
  map_add' := comm_add a
  map_smul' b T := by
    ext z
    simp only [comm_apply, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma comm_val (a : A) (T : Ops k A) (z : A) : comm a T z = T (a * z) - a * T z := rfl

lemma comm_comm (a b : A) : Commute (comm (k := k) a) (comm b) := by
  apply LinearMap.ext
  intro T
  apply LinearMap.ext
  intro z
  have h : a * (b * z) = b * (a * z) := by ring
  simp only [Module.End.mul_apply, comm_val, map_sub, h]
  ring

lemma smul_order (b : A) {n : ℕ} {T : Ops k A} (h : IsDiffOp k A n T) :
    IsDiffOp k A n (b • T) := by
  induction n generalizing T with
  | zero =>
    intro a z
    change b * T (a * z) = a * (b * T z)
    rw [show T (a * z) = a * T z from h a z]
    ring
  | succ n ih =>
    intro a
    change IsDiffOp k A n (comm a (b • T))
    rw [map_smul]
    exact ih (h a)

lemma order0_mul {T : Ops k A} (h : IsDiffOp k A 0 T) (z : A) : T z = z * T 1 := by
  simpa [smul_eq_mul] using h z 1

def symbolDerivation (T : Ops k A) (h : IsDiffOp k A 1 T) : Derivation k A A where
  toLinearMap := T - LinearMap.mulLeft k (T 1)
  map_one_eq_zero' := by simp
  leibniz' a b := by
    have eq := order0_mul (h a) b
    change T (a * b) - a * T b = b * (T (a * 1) - a * T 1) at eq
    simp only [mul_one] at eq
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, smul_eq_mul]
    linear_combination eq

lemma symbol_apply (T : Ops k A) (h : IsDiffOp k A 1 T) (a : A) :
    symbolDerivation T h a = comm a T 1 := by
  change T a - T 1 * a = T (a * 1) - a * T 1
  rw [mul_one, mul_comm a]

end RingEnd
end DiffProof

open DiffProof

namespace EllProof

open Polynomial
open scoped Classical

variable {k : Type} [Field k] [CharZero k]

noncomputable abbrev φ : (EllRing k) →+* (EllOverlap k) := algebraMap _ _
noncomputable abbrev x : (EllOverlap k) := φ (ellX k)
noncomputable abbrev y : (EllOverlap k) := φ (ellY k)
noncomputable abbrev v : (EllOverlap k) := IsLocalization.Away.invSelf (ellY k)
noncomputable abbrev u : (EllOverlap k) := x * v

lemma yv : (y : (EllOverlap k)) * v = 1 := IsLocalization.Away.mul_invSelf (ellY k)

lemma relR : ellY k ^ 2 = ellX k ^ 3 - ellX k := by
  apply QuadraticAlgebra.ext <;> simp [ellX, ellY, pow_succ, QuadraticAlgebra.omega]

lemma rel : (y : (EllOverlap k)) ^ 2 = x ^ 3 - x := by
  simpa only [map_pow, map_sub] using congrArg φ (relR (k := k))

lemma cubic_degree : ((X : k[X]) ^ 3 - X).natDegree = 3 := by
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp

-- The distinct weights of the two polynomial components prevent cancellation in the norm.
noncomputable def wt (a : (EllRing k)) : ℕ := a.norm.natDegree

lemma wt_formula (a : (EllRing k)) :
    wt a = max (2 * a.re.natDegree) (if a.im = 0 then 0 else 3 + 2 * a.im.natDegree) := by
  have hn : a.norm = a.re ^ 2 - ((X : k[X]) ^ 3 - X) * a.im ^ 2 := by
    simp [QuadraticAlgebra.norm_def, pow_two, mul_assoc]
  rw [wt, hn]
  by_cases hi : a.im = 0
  · simp [hi, natDegree_pow]
  have hc : (X : k[X]) ^ 3 - X ≠ 0 := by
    intro h
    have := cubic_degree (k := k)
    rw [h, natDegree_zero] at this
    omega
  have hd : (((X : k[X]) ^ 3 - X) * a.im ^ 2).natDegree = 3 + 2 * a.im.natDegree := by
    rw [natDegree_mul hc (pow_ne_zero _ hi), cubic_degree, natDegree_pow]
  rw [if_neg hi]
  rcases lt_or_gt_of_ne (show 2 * a.re.natDegree ≠ 3 + 2 * a.im.natDegree by omega) with h | h
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by rwa [hd, natDegree_pow]), hd, max_eq_right h.le]
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [hd, natDegree_pow]), natDegree_pow,
      max_eq_left h.le]

lemma norm_ne {a : (EllRing k)} (ha : a ≠ 0) : a.norm ≠ 0 := by
  intro hz
  have hwt := wt_formula a
  have hw : wt a = 0 := by simp [wt, hz]
  rw [hw] at hwt
  have hi : a.im = 0 := by
    by_contra hi
    rw [if_neg hi] at hwt
    have := le_max_right (2 * a.re.natDegree) (3 + 2 * a.im.natDegree)
    omega
  have hr : a.re = 0 := by
    simpa [QuadraticAlgebra.norm_def, hi] using hz
  exact ha (QuadraticAlgebra.ext hr hi)

instance : IsDomain (EllRing k) := by
  letI : NoZeroDivisors (EllRing k) := ⟨by
    intro a b hab
    by_contra! h
    exact (mul_ne_zero (norm_ne h.1) (norm_ne h.2)) (by rw [← map_mul, hab, QuadraticAlgebra.norm_zero])⟩
  exact NoZeroDivisors.to_isDomain _

lemma yR_ne : ellY k ≠ 0 := by
  intro h
  have := congrArg QuadraticAlgebra.im h
  simpa [ellY, QuadraticAlgebra.omega] using this

lemma phi_inj : Function.Injective (φ : (EllRing k) →+* (EllOverlap k)) :=
  IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors yR_ne)

instance : IsDomain (EllOverlap k) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (EllOverlap k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (yR_ne (k := k)))

lemma wt_mul {a b : (EllRing k)} (ha : a ≠ 0) (hb : b ≠ 0) :
    wt (a * b) = wt a + wt b := by
  simp only [wt, map_mul]
  exact natDegree_mul (norm_ne ha) (norm_ne hb)

lemma wt_mul_le (a b : (EllRing k)) : wt (a * b) ≤ wt a + wt b := by
  simp only [wt, map_mul]
  exact natDegree_mul_le

lemma wt_pow (a : (EllRing k)) (n : ℕ) : wt (a ^ n) = n * wt a := by
  simp [wt, natDegree_pow]

lemma wt_le (a : (EllRing k)) (d : ℕ) :
    wt a ≤ d ↔ 2 * a.re.natDegree ≤ d ∧ (a.im = 0 ∨ 3 + 2 * a.im.natDegree ≤ d) := by
  rw [wt_formula, max_le_iff]
  by_cases h : a.im = 0 <;> simp [h]

lemma wt_add_le {a b : (EllRing k)} {d : ℕ} (ha : wt a ≤ d) (hb : wt b ≤ d) :
    wt (a + b) ≤ d := by
  rw [wt_le] at ha hb ⊢
  refine ⟨?_, ?_⟩
  · have := natDegree_add_le a.re b.re
    simp only [QuadraticAlgebra.re_add]
    rw [le_max_iff] at this
    omega
  · simp only [QuadraticAlgebra.im_add]
    rcases ha.2 with h | h
    · simpa [h] using hb.2
    rcases hb.2 with h' | h'
    · simpa [h'] using (Or.inr h : a.im = 0 ∨ _)
    refine Or.inr ?_
    have := natDegree_add_le a.im b.im
    rw [le_max_iff] at this
    omega

@[simp] lemma wt_x : wt (ellX k) = 2 := by simp [wt_formula, ellX]
@[simp] lemma wt_y : wt (ellY k) = 3 := by simp [wt_formula, ellY, QuadraticAlgebra.omega]
@[simp] lemma wt_one : wt (1 : (EllRing k)) = 0 := by simp [wt]
@[simp] lemma wt_zero : wt (0 : (EllRing k)) = 0 := by simp [wt]

lemma xR_ne : ellX k ≠ 0 := by
  intro h
  have := wt_x (k := k)
  rw [h, wt_zero] at this
  omega

def regularAtInfinity (f : (EllOverlap k)) : Prop :=
  ∃ (n : ℕ) (a : (EllRing k)), f * y ^ n = φ a ∧ wt a ≤ 3 * n

lemma atInf_of_chart1 {f : (EllOverlap k)} (hf : f ∈ ellChart1 k) : regularAtInfinity f := by
  refine Algebra.adjoin_induction (p := fun a _ => regularAtInfinity a) ?_ ?_ ?_ ?_ hf
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨1, ellX k, by simp [u, mul_assoc, mul_comm v y, yv], by simp⟩
    · exact ⟨1, 1, by simp [mul_comm v y, yv], by simp⟩
  · intro c
    refine ⟨0, algebraMap k (EllRing k) c, ?_, ?_⟩
    · simp [← IsScalarTower.algebraMap_apply]
    · simp [wt_formula, IsScalarTower.algebraMap_eq k (Polynomial k) (EllRing k)]
  · rintro f g _ _ ⟨n, a, ha, hwa⟩ ⟨m, b, hb, hwb⟩
    refine ⟨n + m, a * ellY k ^ m + b * ellY k ^ n, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, add_mul, pow_add, ← ha, ← hb]
      ring
    · apply wt_add_le
      · have := wt_mul_le a (ellY k ^ m)
        rw [wt_pow, wt_y] at this
        omega
      · have := wt_mul_le b (ellY k ^ n)
        rw [wt_pow, wt_y] at this
        omega
  · rintro f g _ _ ⟨n, a, ha, hwa⟩ ⟨m, b, hb, hwb⟩
    refine ⟨n + m, a * b, ?_, ?_⟩
    · simp only [map_mul, pow_add, ← ha, ← hb]
      ring
    · have := wt_mul_le a b
      omega

lemma wt_of_atInf {f : (EllOverlap k)} (hf : regularAtInfinity f)
    {a : (EllRing k)} {n : ℕ} (h : f * y ^ n = φ a) : wt a ≤ 3 * n := by
  obtain ⟨m, b, hb, hwb⟩ := hf
  by_cases ha : a = 0
  · simp [ha]
  have he : a * ellY k ^ m = b * ellY k ^ n := phi_inj (by
    simp only [map_mul, map_pow, ← h, ← hb]
    ring)
  have hb0 : b ≠ 0 := by
    intro hz
    exact mul_ne_zero ha (pow_ne_zero _ yR_ne) (by simpa [hz] using he)
  have hw := congrArg wt he
  rw [wt_mul ha (pow_ne_zero _ yR_ne), wt_mul hb0 (pow_ne_zero _ yR_ne), wt_pow, wt_pow,
    wt_y] at hw
  omega

lemma x_chart0 : (x : (EllOverlap k)) ∈ ellChart0 k := ⟨ellX k, rfl⟩
lemma y_chart0 : (y : (EllOverlap k)) ∈ ellChart0 k := ⟨ellY k, rfl⟩
lemma u_chart1 : (u : (EllOverlap k)) ∈ ellChart1 k := Algebra.subset_adjoin (by simp [u])
lemma v_chart1 : (v : (EllOverlap k)) ∈ ellChart1 k := Algebra.subset_adjoin (by simp [v])

lemma x_times_inverse : (x : (EllOverlap k)) * (u ^ 2 - v ^ 2) = 1 := by
  calc
    x * (u ^ 2 - v ^ 2) = (x ^ 3 - x) * v ^ 2 := by ring
    _ = 1 := by rw [← rel, ← mul_pow, yv, one_pow]

noncomputable abbrev uSymbol : (EllOverlap k) := -1 - 2 * u * v

noncomputable abbrev uNumerator : (EllRing k) := -(ellY k ^ 2) - 2 * ellX k

lemma P_repr : (uSymbol : (EllOverlap k)) * y ^ 2 = φ uNumerator := by
  calc
    uSymbol * y ^ 2 = -y ^ 2 - 2 * x * (y * v) ^ 2 := by ring
    _ = φ uNumerator := by
      simp only [yv, one_pow, mul_one, map_sub, map_neg, map_pow, map_mul, map_ofNat]

lemma wt_numP : wt (uNumerator : (EllRing k)) = 6 := by
  have hr : (uNumerator : (EllRing k)) = algebraMap k[X] (EllRing k) (-(X ^ 3 - X) - 2 * X) := by
    change -(ellY k ^ 2) - 2 * ellX k = _
    rw [relR]
    simp only [ellX, map_sub, map_neg, map_pow, map_mul, map_ofNat]
  have h : (-(X ^ 3 - X) - 2 * X : k[X]).natDegree = 3 := by
    have hh : -(X ^ 3 - X) - 2 * X = -(X ^ 3 + X : k[X]) := by ring
    rw [hh, natDegree_neg, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  rw [hr, wt, QuadraticAlgebra.norm_algebraMap, natDegree_pow, h]

lemma no_pole {a : (EllRing k)} {n : ℕ} (h : (x : (EllOverlap k)) * uSymbol ^ n * φ a ∈ ellChart1 k) : a = 0 := by
  by_contra ha
  have hrepr : (x * uSymbol ^ n * φ a : (EllOverlap k)) * y ^ (2 * n) = φ (ellX k * uNumerator ^ n * a) := by
    calc
      _ = x * (uSymbol * y ^ 2) ^ n * φ a := by rw [pow_mul, mul_pow]; ring
      _ = _ := by rw [P_repr, map_mul, map_mul, map_pow]
  have hw := wt_of_atInf (atInf_of_chart1 h) hrepr
  have hnum : (uNumerator : (EllRing k)) ≠ 0 := by
    intro hz
    have := wt_numP (k := k)
    rw [hz, wt_zero] at this
    omega
  rw [wt_mul (mul_ne_zero xR_ne (pow_ne_zero _ hnum)) ha, wt_mul xR_ne (pow_ne_zero _ hnum),
    wt_pow, wt_x, wt_numP] at hw
  omega

-- These coefficients give a Bézout identity for the derivatives of x and y.
noncomputable abbrev alpha : (EllOverlap k) := -9 * x * y
noncomputable abbrev beta : (EllOverlap k) := 6 * x ^ 2 - 4

noncomputable def weightedComm : Module.End (EllOverlap k) (Ops k (EllOverlap k))  := (alpha : (EllOverlap k)) • comm (k := k) (x : (EllOverlap k)) + (beta : (EllOverlap k)) • comm (k := k) (y : (EllOverlap k))

lemma weightedComm_at (T : Ops k (EllOverlap k)) (z : (EllOverlap k)) :
    weightedComm T z = alpha * comm (k := k) (x : (EllOverlap k)) T z + beta * comm (k := k) (y : (EllOverlap k)) T z := rfl

lemma bezout : (alpha : (EllOverlap k)) * (2 * y) + beta * (3 * x ^ 2 - 1) = 4 := by
  linear_combination (-18 * x) * (rel (k := k))

lemma four_ne : (4 : (EllOverlap k)) ≠ 0 := by
  simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap k (EllOverlap k))).2 (show (4 : k) ≠ 0 by norm_num)

lemma deriv_rel (D : Derivation k (EllOverlap k) (EllOverlap k)) :
    (2 * y) * D y = (3 * x ^ 2 - 1) * D x := by
  have h := congrArg D (rel (k := k))
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub] at h
  linear_combination h

lemma deriv_zero (D : Derivation k (EllOverlap k) (EllOverlap k)) (hx : D x = 0) (hy : D y = 0) : D = 0 := by
  let F : k[X] →+* (EllOverlap k) := φ.comp (algebraMap k[X] (EllRing k))
  have hF (f : k[X]) : D (F f) = 0 := by
    induction f using Polynomial.induction_on with
    | C c =>
      change D (φ (algebraMap k[X] (EllRing k) (Polynomial.C c))) = 0
      rw [show Polynomial.C c = algebraMap k k[X] c by rfl,
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact D.map_algebraMap c
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | monomial n c ih =>
      have hp : Polynomial.C c * X ^ (n + 1) = (Polynomial.C c * X ^ n) * X := by
        rw [pow_succ, mul_assoc]
      calc
        D (F (Polynomial.C c * X ^ (n + 1))) = D (F (Polynomial.C c * X ^ n) * F X) :=
          congrArg (fun p : k[X] => D (F p)) hp |>.trans (congrArg D (F.map_mul _ _))
        _ = 0 := by rw [D.leibniz, ih, show F X = x from rfl, hx, smul_zero, smul_zero, add_zero]
  have hRing (a : (EllRing k)) : D (φ a) = 0 := by
    have h : a = algebraMap k[X] (EllRing k) a.re + algebraMap k[X] (EllRing k) a.im * ellY k := by
      apply QuadraticAlgebra.ext <;> simp [ellY, QuadraticAlgebra.omega]
    conv_lhs => rw [h]
    simp only [map_add, map_mul, D.leibniz]
    change D (F a.re) + (F a.im • D y + y • D (F a.im)) = 0
    simp [hF, hy]
  ext f
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (ellY k) f
  have hh := congrArg D ha
  change D (f * y ^ n) = D (φ a) at hh
  have hpow : D (y ^ n) = 0 := by simp [D.leibniz_pow, hy, nsmul_eq_mul]
  rw [D.leibniz, hRing, hpow, smul_zero, zero_add, smul_eq_mul] at hh
  have hy0 : (y : (EllOverlap k)) ≠ 0 := by simpa only [map_zero] using (phi_inj (k := k)).ne (yR_ne (k := k))
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hy0)

lemma symbol_weights (T : Ops k (EllOverlap k)) (h : IsDiffOp k (EllOverlap k) 1 T) :
    (4 : (EllOverlap k)) * symbolDerivation T h x = (2 * y) * weightedComm T 1 ∧
    (4 : (EllOverlap k)) * symbolDerivation T h y = (3 * x ^ 2 - 1) * weightedComm T 1 := by
  let D := symbolDerivation T h
  have hs : weightedComm T 1 = alpha * D x + beta * D y := by rw [weightedComm_at, symbol_apply, symbol_apply]
  have hr := deriv_rel D
  have hb := bezout (k := k)
  constructor
  · change (4 : (EllOverlap k)) * D x = _
    rw [hs]
    linear_combination -D x * hb - beta * hr
  · change (4 : (EllOverlap k)) * D y = _
    rw [hs]
    linear_combination -D y * hb + alpha * hr

lemma comm_u_first (T : Ops k (EllOverlap k)) (h : IsDiffOp k (EllOverlap k) 1 T) :
    (4 : (EllOverlap k)) • comm (k := k) (u : (EllOverlap k)) T = (uSymbol : (EllOverlap k)) • weightedComm T := by
  let D := symbolDerivation T h
  obtain ⟨hx, hy⟩ := symbol_weights T h
  change (4 : (EllOverlap k)) * D x = _ at hx
  change (4 : (EllOverlap k)) * D y = _ at hy
  have hu : (u : (EllOverlap k)) * y = x := by calc
    u * y = x * (y * v) := by ring
    _ = x := by rw [yv, mul_one]
  have hh := congrArg D hu
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hh
  have hp : (v : (EllOverlap k)) * ((2 * y) - u * (3 * x ^ 2 - 1)) = uSymbol := by
    calc
      _ = 2 * (y * v) - (3 * x ^ 3 - x) * v ^ 2 := by ring
      _ = uSymbol := by
        have he : (3 * x ^ 3 - x : (EllOverlap k)) * v ^ 2 = 3 + 2 * u * v := by
          calc
            _ = 3 * ((x ^ 3 - x) * v ^ 2) + 2 * u * v := by ring
            _ = _ := by rw [← rel, ← mul_pow, yv, one_pow, mul_one]
        rw [he, yv]
        ring
  have hD : (4 : (EllOverlap k)) * D u = uSymbol * weightedComm T 1 := by
    rw [← hp]
    linear_combination ((4 : (EllOverlap k)) * v) * hh + v * hx - (v * u) * hy
      - (4 * D u) * (yv (k := k))
  have hS : IsDiffOp k (EllOverlap k) 0 (weightedComm T) := add_order (smul_order _ (h x)) (smul_order _ (h y))
  ext z
  change (4 : (EllOverlap k)) * comm (k := k) (u : (EllOverlap k)) T z = uSymbol * weightedComm T z
  have hz := order0_mul (h u) z
  change comm (k := k) (u : (EllOverlap k)) T z = z * comm (k := k) (u : (EllOverlap k)) T 1 at hz
  rw [hz, order0_mul hS z, ← symbol_apply T h (u : (EllOverlap k))]
  linear_combination z * hD

lemma weightedComm_lowers {n : ℕ} {T : Ops k (EllOverlap k)} (h : IsDiffOp k (EllOverlap k) (n + 1) T) :
    IsDiffOp k (EllOverlap k) n (weightedComm T) := add_order (smul_order (alpha : (EllOverlap k)) (h x)) (smul_order (beta : (EllOverlap k)) (h y))

lemma weightedComm_first_zero {T : Ops k (EllOverlap k)} (h : IsDiffOp k (EllOverlap k) 1 T) (hz : weightedComm T = 0) :
    IsDiffOp k (EllOverlap k) 0 T := by
  let D := symbolDerivation T h
  obtain ⟨hx, hy⟩ := symbol_weights T h
  rw [hz, LinearMap.zero_apply, mul_zero] at hx hy
  have hD := deriv_zero D ((mul_eq_zero.mp hx).resolve_left four_ne)
    ((mul_eq_zero.mp hy).resolve_left four_ne)
  apply (ord_zero_iff T).2
  intro a
  ext z
  change comm a T z = 0
  have hz' := order0_mul (h a) z
  change comm a T z = z * comm a T 1 at hz'
  rw [hz', ← symbol_apply]
  change z * D a = 0
  simp [hD]

lemma weightedComm_comm (a : (EllOverlap k)) : Commute (comm (k := k) a) weightedComm := by
  apply LinearMap.ext
  intro T
  change comm a ((alpha : (EllOverlap k)) • comm (k := k) (x : (EllOverlap k)) T + (beta : (EllOverlap k)) • comm (k := k) (y : (EllOverlap k)) T) =
    (alpha : (EllOverlap k)) • comm (k := k) (x : (EllOverlap k)) (comm a T) + (beta : (EllOverlap k)) • comm (k := k) (y : (EllOverlap k)) (comm a T)
  simp only [map_add, map_smul]
  rw [show comm a (comm (k := k) (x : (EllOverlap k)) T) = comm (k := k) (x : (EllOverlap k)) (comm a T) from
      LinearMap.congr_fun (comm_comm (k := k) a x).eq T,
    show comm a (comm (k := k) (y : (EllOverlap k)) T) = comm (k := k) (y : (EllOverlap k)) (comm a T) from
      LinearMap.congr_fun (comm_comm (k := k) a y).eq T]

lemma comm_pow_lowers (a : (EllOverlap k)) (n j : ℕ) {T : Ops k (EllOverlap k)}
    (h : IsDiffOp k (EllOverlap k) (n + j) T) : IsDiffOp k (EllOverlap k) j (((comm a) ^ n) T) := by
  induction n generalizing T with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply]
    have hn : IsDiffOp k (EllOverlap k) (n + j + 1) T := by simpa only [Nat.add_right_comm] using h
    exact ih (hn a)

lemma weightedComm_pow_lowers (n j : ℕ) {T : Ops k (EllOverlap k)}
    (h : IsDiffOp k (EllOverlap k) (n + j) T) : IsDiffOp k (EllOverlap k) j ((weightedComm ^ n) T) := by
  induction n generalizing T with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply]
    have hn : IsDiffOp k (EllOverlap k) (n + j + 1) T := by simpa only [Nat.add_right_comm] using h
    exact ih (weightedComm_lowers hn)

-- Compare the two iterated commutators by applying the first-order identity at the last step.
lemma top_compare (n : ℕ) {T : Ops k (EllOverlap k)} (h : IsDiffOp k (EllOverlap k) n T) :
    (4 : (EllOverlap k)) ^ n • ((comm (k := k) (u : (EllOverlap k)) ^ n) T) = (uSymbol : (EllOverlap k)) ^ n • ((weightedComm ^ n) T) := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    have ht := comm_u_first _ (comm_pow_lowers u n 1 h)
    have hc : weightedComm ((comm (k := k) (u : (EllOverlap k)) ^ n) T) = (comm (k := k) (u : (EllOverlap k)) ^ n) (weightedComm T) :=
      LinearMap.congr_fun ((weightedComm_comm (k := k) u).symm.pow_right n).eq T
    calc
      _ = (4 : (EllOverlap k)) ^ n • ((4 : (EllOverlap k)) • comm (k := k) (u : (EllOverlap k)) ((comm (k := k) (u : (EllOverlap k)) ^ n) T)) := by
        simp only [pow_succ' (comm (k := k) (u : (EllOverlap k))), Module.End.mul_apply, pow_succ (4 : (EllOverlap k)), mul_smul]
      _ = (uSymbol : (EllOverlap k)) • ((4 : (EllOverlap k)) ^ n • ((comm (k := k) (u : (EllOverlap k)) ^ n) (weightedComm T))) := by
        rw [ht, hc, smul_comm ((4 : (EllOverlap k)) ^ n) (uSymbol : (EllOverlap k))]
      _ = _ := by
        rw [ih (weightedComm_lowers h), ← mul_smul]
        simp only [pow_succ' (uSymbol : (EllOverlap k)), pow_succ (weightedComm (k := k)), Module.End.mul_apply]

lemma lower_of_top_zero (n : ℕ) {T : Ops k (EllOverlap k)} (h : IsDiffOp k (EllOverlap k) (n + 1) T)
    (hz : (weightedComm ^ (n + 1)) T = 0) : IsDiffOp k (EllOverlap k) n T := by
  induction n generalizing T with
  | zero => exact weightedComm_first_zero h (by simpa using hz)
  | succ n ih =>
    have ho : IsDiffOp k (EllOverlap k) 0 ((weightedComm ^ (n + 1)) T) :=
      weightedComm_first_zero (weightedComm_pow_lowers (n + 1) 1 h) (by simpa only [pow_succ' (weightedComm (k := k)), Module.End.mul_apply] using hz)
    intro a
    apply ih (h a)
    change (weightedComm ^ (n + 1)) (comm a T) = 0
    rw [show (weightedComm ^ (n + 1)) (comm a T) = comm a ((weightedComm ^ (n + 1)) T) from
      LinearMap.congr_fun ((weightedComm_comm a).symm.pow_left (n + 1)).eq T]
    exact (ord_zero_iff _).mp ho a

lemma weightedComm_preserves (T : Ops k (EllOverlap k)) (h : ∀ f ∈ ellChart0 k, T f ∈ ellChart0 k) :
    ∀ f ∈ ellChart0 k, weightedComm T f ∈ ellChart0 k := by
  have ha : (alpha : (EllOverlap k)) ∈ ellChart0 k :=
    (ellChart0 k).mul_mem ((ellChart0 k).mul_mem ((ellChart0 k).neg_mem (by simp)) x_chart0) y_chart0
  have hb : (beta : (EllOverlap k)) ∈ ellChart0 k :=
    (ellChart0 k).sub_mem ((ellChart0 k).mul_mem (by simp) ((ellChart0 k).pow_mem x_chart0 2)) (by simp)
  intro f hf
  rw [weightedComm_at, comm_val, comm_val]
  exact (ellChart0 k).add_mem
    ((ellChart0 k).mul_mem ha ((ellChart0 k).sub_mem
      (h _ ((ellChart0 k).mul_mem x_chart0 hf)) ((ellChart0 k).mul_mem x_chart0 (h _ hf))))
    ((ellChart0 k).mul_mem hb ((ellChart0 k).sub_mem
      (h _ ((ellChart0 k).mul_mem y_chart0 hf)) ((ellChart0 k).mul_mem y_chart0 (h _ hf))))

lemma weightedComm_pow_preserves (n : ℕ) (T : Ops k (EllOverlap k))
    (h : ∀ f ∈ ellChart0 k, T f ∈ ellChart0 k) :
    ∀ f ∈ ellChart0 k, (weightedComm ^ n) T f ∈ ellChart0 k := by
  induction n generalizing T with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply]
    exact ih _ (weightedComm_preserves _ h)

lemma u_pow_preserves (n : ℕ) (T : Ops k (EllOverlap k))
    (h : ∀ f ∈ ellChart1 k, T (x * f) ∈ ellChart1 k) :
    ∀ f ∈ ellChart1 k, (comm (k := k) (u : (EllOverlap k)) ^ n) T (x * f) ∈ ellChart1 k := by
  induction n generalizing T with
  | zero => simpa using h
  | succ n ih =>
    simp only [pow_succ, Module.End.mul_apply]
    apply ih
    intro f hf
    rw [comm_val, show u * (x * f) = x * (u * f) by ring]
    exact (ellChart1 k).sub_mem (h _ ((ellChart1 k).mul_mem u_chart1 hf))
      ((ellChart1 k).mul_mem u_chart1 (h _ hf))

lemma top_vanish (n : ℕ) (T : Ops k (EllOverlap k)) (ho : IsDiffOp k (EllOverlap k) n T)
    (h0 : ∀ f ∈ ellChart0 k, T f ∈ ellChart0 k)
    (h1 : ∀ f ∈ ellChart1 k, T (x * f) ∈ ellChart1 k) : (weightedComm ^ n) T = 0 := by
  obtain ⟨a, ha⟩ := weightedComm_pow_preserves n T h0 1 (one_mem _)
  change φ a = (weightedComm ^ n) T 1 at ha
  have hmem : (comm (k := k) (u : (EllOverlap k)) ^ n) T x ∈ ellChart1 k := by
    simpa only [mul_one] using u_pow_preserves n T h1 1 (one_mem _)
  have he := LinearMap.congr_fun (top_compare n ho) (x : (EllOverlap k))
  change (4 : (EllOverlap k)) ^ n * (comm (k := k) (u : (EllOverlap k)) ^ n) T x = uSymbol ^ n * (weightedComm ^ n) T x at he
  rw [order0_mul (weightedComm_pow_lowers n 0 ho) x, ← ha] at he
  have hpole : x * uSymbol ^ n * φ a ∈ ellChart1 k := by
    rw [show x * uSymbol ^ n * φ a = uSymbol ^ n * (x * φ a) by ring, ← he]
    exact (ellChart1 k).mul_mem ((ellChart1 k).pow_mem (by simp) n) hmem
  have haz := no_pole hpole
  ext z
  rw [order0_mul (weightedComm_pow_lowers n 0 ho) z, ← ha, haz, map_zero, mul_zero, LinearMap.zero_apply]

lemma zero_of_global (T : Ops k (EllOverlap k)) (h : IsEllGlobalDiffOp k T) : T = 0 := by
  obtain ⟨⟨n, hn⟩, h0, h1⟩ := h
  have h1' : ∀ f ∈ ellChart1 k, T (x * f) ∈ ellChart1 k :=
    fun f hf => h1 _ (Submodule.mem_map.mpr ⟨f, hf, rfl⟩)
  clear h1
  induction n with
  | zero => simpa using top_vanish 0 T hn h0 h1'
  | succ n ih => exact ih (lower_of_top_zero n hn (top_vanish (n + 1) T hn h0 h1'))

lemma E_wt {a : (EllRing k)} (h : φ a ∈ ellGlobalSectionsE k) : wt a ≤ 2 := by
  have h' : φ a ∈ ellBundleE1 k := h.2
  obtain ⟨g, hg, hga⟩ := Submodule.mem_map.mp h'
  change g ∈ ellChart1 k at hg
  change x * g = φ a at hga
  obtain ⟨n, b, hb, hwb⟩ := atInf_of_chart1 hg
  by_cases ha : a = 0
  · simp [ha]
  have he : a * ellY k ^ n = ellX k * b := phi_inj (by
    simp only [map_mul, map_pow, ← hga, ← hb, mul_assoc])
  have hb0 : b ≠ 0 := by
    intro hh
    exact mul_ne_zero ha (pow_ne_zero _ yR_ne) (by simpa [hh] using he)
  have hh := congrArg wt he
  rw [wt_mul ha (pow_ne_zero _ yR_ne), wt_mul xR_ne hb0, wt_pow, wt_x, wt_y] at hh
  omega

lemma E_one : (1 : (EllOverlap k)) ∈ ellGlobalSectionsE k :=
  ⟨one_mem (ellChart0 k), Submodule.mem_map.mpr ⟨u ^ 2 - v ^ 2,
    (ellChart1 k).sub_mem ((ellChart1 k).pow_mem u_chart1 2) ((ellChart1 k).pow_mem v_chart1 2),
    x_times_inverse⟩⟩

lemma E_x : (x : (EllOverlap k)) ∈ ellGlobalSectionsE k :=
  ⟨x_chart0, Submodule.mem_map.mpr ⟨1, one_mem (ellChart1 k), mul_one _⟩⟩

lemma F_one : (1 : (EllOverlap k)) ∈ ellGlobalSectionsF k := ⟨one_mem (ellChart0 k), one_mem (ellChart1 k)⟩

lemma fromPoly {a : (EllRing k)} (hi : a.im = 0) :
    a = algebraMap k[X] (EllRing k) a.re := QuadraticAlgebra.ext rfl (by simpa using hi)

lemma re_linear (a : (EllRing k)) (h : wt a ≤ 2) :
    a.re = Polynomial.C (a.re.coeff 0) + Polynomial.C (a.re.coeff 1) * X := by
  have hh := (wt_le a 2).1 h
  simpa [Finset.sum_range_succ] using a.re.as_sum_range_C_mul_X_pow' (n := 2) (by omega)

lemma im_zero (a : (EllRing k)) {d : ℕ} (hd : d ≤ 2) (h : wt a ≤ d) : a.im = 0 := by
  rcases ((wt_le a d).1 h).2 with h | h
  · exact h
  · omega

lemma lin_repr (c d : k) :
    φ (algebraMap k[X] (EllRing k) (Polynomial.C c + Polynomial.C d * X)) = c • (1 : (EllOverlap k)) + d • x := by
  simp only [map_add, map_mul, Algebra.smul_def, mul_one, x, ellX]
  change φ (algebraMap k[X] (EllRing k) (algebraMap k k[X] c)) +
    φ (algebraMap k[X] (EllRing k) (algebraMap k k[X] d)) * φ (algebraMap k[X] (EllRing k) X) = _
  simp only [← IsScalarTower.algebraMap_apply]

lemma lin_repr_inj {c d c' d' : k}
    (h : c • (1 : (EllOverlap k)) + d • x = c' • 1 + d' • x) : c = c' ∧ d = d' := by
  rw [← lin_repr, ← lin_repr] at h
  have he := congrArg QuadraticAlgebra.re (phi_inj h)
  change Polynomial.C c + Polynomial.C d * X = Polynomial.C c' + Polynomial.C d' * X at he
  constructor
  · simpa using congrArg (fun p : k[X] => p.coeff 0) he
  · simpa using congrArg (fun p : k[X] => p.coeff 1) he

noncomputable def eMap : (k × k) →ₗ[k] ellGlobalSectionsE k :=
  (LinearMap.toSpanSingleton k _ ⟨1, E_one⟩).comp (LinearMap.fst k k k) +
    (LinearMap.toSpanSingleton k _ ⟨x, E_x⟩).comp (LinearMap.snd k k k)

noncomputable def fMap : k →ₗ[k] ellGlobalSectionsF k :=
  LinearMap.toSpanSingleton k _ ⟨1, F_one⟩

lemma eBij : Function.Bijective (eMap (k := k)) := by
  constructor
  · intro a b h
    have hh := congrArg Subtype.val h
    change a.1 • (1 : (EllOverlap k)) + a.2 • x = b.1 • 1 + b.2 • x at hh
    exact Prod.ext (lin_repr_inj hh).1 (lin_repr_inj hh).2
  · intro f
    obtain ⟨a, ha⟩ := f.property.1
    change φ a = f.val at ha
    have hw := E_wt (ha.symm ▸ f.property)
    refine ⟨(a.re.coeff 0, a.re.coeff 1), Subtype.ext ?_⟩
    change a.re.coeff 0 • (1 : (EllOverlap k)) + a.re.coeff 1 • x = f.val
    rw [← lin_repr, ← re_linear a hw, ← fromPoly (im_zero a (le_refl 2) hw), ha]

lemma fBij : Function.Bijective (fMap (k := k)) := by
  constructor
  · intro a b h
    have hh := congrArg Subtype.val h
    change a • (1 : (EllOverlap k)) = b • 1 at hh
    exact (lin_repr_inj (d := 0) (d' := 0) (by simpa only [zero_smul, add_zero] using hh)).1
  · intro f
    obtain ⟨a, ha⟩ := f.property.1
    change φ a = f.val at ha
    have hw := wt_of_atInf (atInf_of_chart1 f.property.2) (n := 0) (by simpa using ha.symm)
    have hr := (wt_le a 0).1 hw
    have hp := Polynomial.eq_C_of_natDegree_le_zero (p := a.re) (by omega)
    refine ⟨a.re.coeff 0, Subtype.ext ?_⟩
    have he := lin_repr (a.re.coeff 0) 0
    simp only [Polynomial.C_0, zero_mul, add_zero, zero_smul] at he
    change a.re.coeff 0 • (1 : (EllOverlap k)) = f.val
    rw [← he, ← hp, ← fromPoly (im_zero a (d := 0) (by decide) hw), ha]

lemma elliptic :
    Module.Finite k (ellGlobalSectionsE k) ∧
    Module.finrank k (ellGlobalSectionsE k) = 2 ∧
    Module.finrank k (ellGlobalSectionsF k) = 1 ∧
    (∀ T : (EllOverlap k) →ₗ[k] (EllOverlap k), IsEllGlobalDiffOp k T → T = 0) ∧
    (∃ L : ellGlobalSectionsE k →ₗ[k] ellGlobalSectionsF k,
      ∀ T : (EllOverlap k) →ₗ[k] (EllOverlap k), IsEllGlobalDiffOp k T →
        ∃ m : ellGlobalSectionsE k, T m.1 ≠ (L m).1) := by
  let e := LinearEquiv.ofBijective eMap (eBij (k := k))
  let f := LinearEquiv.ofBijective fMap (fBij (k := k))
  have hrE : Module.finrank k (ellGlobalSectionsE k) = 2 := by
    rw [← e.finrank_eq, Module.finrank_prod]
    simp
  have hrF : Module.finrank k (ellGlobalSectionsF k) = 1 := by
    rw [← f.finrank_eq]
    simp
  refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, hrE, hrF, zero_of_global, ?_⟩
  refine ⟨f.toLinearMap.comp ((LinearMap.fst k k k).comp e.symm.toLinearMap), ?_⟩
  intro T hT
  have hz := zero_of_global T hT
  subst T
  refine ⟨e (1, 0), ?_⟩
  simp only [LinearMap.zero_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.fst_apply]
  change (0 : (EllOverlap k)) ≠ (1 : k) • (1 : (EllOverlap k))
  simp

end EllProof

namespace DensityProof

lemma agree_on_span {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (s : Finset V) (hs : Submodule.span k (↑s : Set V) = ⊤)
    (f g : V →ₗ[k] W) (h : ∀ m ∈ s, f m = g m) : f = g := by
  ext v
  have hv : v ∈ Submodule.span k (↑s : Set V) := hs.ge (Submodule.mem_top)
  induction hv using Submodule.span_induction with
  | mem m hm => exact h m hm
  | zero => simp
  | add m n _ _ hm hn => rw [map_add, map_add, hm, hn]
  | smul a m _ hm => rw [map_smul, map_smul, hm]

lemma jacobson (k D V : Type) [Field k] [Ring D] [Algebra k D]
    [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]
    (hS : IsSimpleModule D V) (hc : ∀ Φ : V →ₗ[D] V, ∃ c : k, ∀ v : V, Φ v = c • v)
    (M : Submodule k V) [Module.Finite k M] (L : M →ₗ[k] V) :
      ∃ d : D, ∀ m : M, d • m.1 = L m := by
  classical
  letI := hS
  obtain ⟨G, hG⟩ := L.exists_extend
  let F : Module.End (Module.End D V) V :=
    { toFun := G
      map_add' := map_add G
      map_smul' := fun Φ v => by
        change G (Φ v) = Φ (G v)
        obtain ⟨c, h⟩ := hc Φ
        simp only [h, map_smul] }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
  obtain ⟨d, hd⟩ := jacobson_density F (s.image Subtype.val)
  let H : V →ₗ[k] V :=
    { toFun := (d • ·)
      map_add' := smul_add d
      map_smul' := fun a v => smul_algebra_smul_comm a d v }
  have he : H.comp M.subtype = G.comp M.subtype :=
    agree_on_span s hs _ _ (fun m hm => (hd m.1 (Finset.mem_image_of_mem Subtype.val hm)).symm)
  rw [hG] at he
  exact ⟨d, LinearMap.congr_fun he⟩

section Polynomial

open MvPolynomial

variable {k σ : Type} [Field k]

def finiteOrderRing (k σ : Type) [Field k] : Subring (Module.End k (MvPolynomial σ k)) where
  carrier := {T | ∃ n, IsDiffOp k (MvPolynomial σ k) n T}
  one_mem' := ⟨0, by intro a p; rfl⟩
  mul_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ => ⟨n + m, order_comp hn hm⟩
  zero_mem' := ⟨0, zero_order 0⟩
  add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ =>
    ⟨max n m, add_order (order_le (le_max_left _ _) hn) (order_le (le_max_right _ _) hm)⟩
  neg_mem' := fun ⟨n, hn⟩ => ⟨n, neg_order hn⟩

noncomputable instance : Module (finiteOrderRing k σ) (MvPolynomial σ k) :=
  Module.compHom _ (finiteOrderRing k σ).subtype

noncomputable def polyMul (b : MvPolynomial σ k) : finiteOrderRing k σ :=
  ⟨LinearMap.mulLeft k b, 0, by
    intro a p
    change b * (a * p) = a * (b * p)
    ring⟩

noncomputable def polyDeriv (i : σ) : finiteOrderRing k σ :=
  ⟨(pderiv (R := k) i).toLinearMap, 1, by
    intro a b p
    change pderiv i (a * (b * p)) - a * pderiv i (b * p) =
      b * (pderiv i (a * p) - a * pderiv i p)
    simp only [pderiv_mul]
    ring⟩

variable [CharZero k]

lemma const_of_derivs_zero (f : MvPolynomial σ k) (h : ∀ i, pderiv i f = 0) :
    f = MvPolynomial.C (coeff 0 f) := by
  classical
  ext d
  by_cases hd : d = 0
  · simp [hd]
  have hi : ∃ i, d i ≠ 0 := by
    by_contra! hn
    exact hd (Finsupp.ext hn)
  obtain ⟨i, hi⟩ := hi
  let m := d - Finsupp.single i 1
  have he : m + Finsupp.single i 1 = d := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [m, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [m, Finsupp.single_eq_of_ne hj]
  have hz := congrArg (coeff m) (h i)
  rw [coeff_pderiv, he, coeff_zero] at hz
  have hn : (m i : k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  have hz' := (mul_eq_zero.mp hz).resolve_right hn
  simpa [coeff_C, Ne.symm hd] using hz'

lemma deriv_degree_lt (f : MvPolynomial σ k) (i : σ) (h : pderiv i f ≠ 0) :
    (pderiv i f).totalDegree < f.totalDegree := by
  classical
  obtain ⟨m, hm, hd⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun m : σ →₀ ℕ => m.sum fun _ n => n)
  have hmf : m + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  have hb := le_totalDegree hmf
  change (pderiv i f).totalDegree = _ at hd
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index] at hb
  · omega
  · rfl

lemma reduce_to_one (f : MvPolynomial σ k) (hf : f ≠ 0) :
    ∃ d : finiteOrderRing k σ, d • f = 1 := by
  induction h : f.totalDegree using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hz : ∀ i, pderiv i f = 0
    · have hc := const_of_derivs_zero f hz
      have hn : coeff 0 f ≠ 0 := by
        intro he
        rw [he, map_zero] at hc
        exact hf hc
      refine ⟨polyMul (MvPolynomial.C (coeff 0 f)⁻¹), ?_⟩
      change MvPolynomial.C (coeff 0 f)⁻¹ * f = 1
      calc
        _ = MvPolynomial.C (coeff 0 f)⁻¹ * MvPolynomial.C (coeff 0 f) :=
          congrArg (MvPolynomial.C (coeff 0 f)⁻¹ * ·) hc
        _ = _ := by rw [← map_mul, inv_mul_cancel₀ hn, map_one]
    · push_neg at hz
      obtain ⟨i, hi⟩ := hz
      have hlt := deriv_degree_lt f i hi
      rw [h] at hlt
      obtain ⟨d, hd⟩ := ih _ hlt _ hi rfl
      exact ⟨d * polyDeriv i, hd⟩

lemma simple : IsSimpleModule (finiteOrderRing k σ) (MvPolynomial σ k) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨inferInstance, ?_⟩
  intro f hf g
  obtain ⟨d, hd⟩ := reduce_to_one f hf
  refine ⟨polyMul g * d, ?_⟩
  change (polyMul g * d) • f = g
  rw [mul_smul, hd]
  exact mul_one g

lemma end_scalar (Φ : Module.End (finiteOrderRing k σ) (MvPolynomial σ k)) :
    ∃ c : k, ∀ f, Φ f = c • f := by
  have hm (f : MvPolynomial σ k) : Φ f = f * Φ 1 := by
    have he := Φ.map_smul (polyMul f) 1
    change Φ (f * 1) = f * Φ 1 at he
    rwa [mul_one] at he
  have hd (i : σ) : pderiv i (Φ 1) = 0 := by
    have he := Φ.map_smul (polyDeriv i) 1
    change Φ (pderiv i 1) = pderiv i (Φ 1) at he
    simpa only [pderiv_one, map_zero] using he.symm
  refine ⟨coeff 0 (Φ 1), fun f => ?_⟩
  calc
    Φ f = f * Φ 1 := hm f
    _ = f * MvPolynomial.C (coeff 0 (Φ 1)) := congrArg (f * ·) (const_of_derivs_zero _ hd)
    _ = _ := by rw [Algebra.smul_def, mul_comm]; rfl

lemma scalar_density (g : Module.End k (MvPolynomial σ k)) (s : Finset (MvPolynomial σ k)) :
    ∃ d : finiteOrderRing k σ, ∀ f ∈ s, d • f = g f := by
  letI := simple (k := k) (σ := σ)
  let G : Module.End (Module.End (finiteOrderRing k σ) (MvPolynomial σ k)) (MvPolynomial σ k) :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun Φ f => by
        change g (Φ f) = Φ (g f)
        obtain ⟨c, hc⟩ := end_scalar Φ
        simp only [hc, map_smul] }
  obtain ⟨d, hd⟩ := jacobson_density G s
  exact ⟨d, fun f hf => (hd f hf).symm⟩

end Polynomial

lemma sum_order {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {J K : Type} [AddCommGroup J] [Module k J] [Module A J] [IsScalarTower k A J]
    [AddCommGroup K] [Module k K] [Module A K] [IsScalarTower k A K]
    {ι : Type} (s : Finset ι) (F : ι → J →ₗ[k] K)
    (h : ∀ i ∈ s, ∃ n, IsDiffOp k A n (F i)) :
    ∃ n, IsDiffOp k A n (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨0, zero_order (k := k) (A := A) (J := J) (K := K) 0⟩
  | insert i s hi ih =>
    obtain ⟨n, hn⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨m, hm⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    exact ⟨max n m, add_order (order_le (le_max_left _ _) hn) (order_le (le_max_right _ _) hm)⟩

lemma affine (k : Type) [Field k] [CharZero k] (r p q : ℕ)
    (M : Submodule k (Fin p → MvPolynomial (Fin r) k)) [Module.Finite k M]
    (L : M →ₗ[k] (Fin q → MvPolynomial (Fin r) k)) :
    ∃ (T : (Fin p → MvPolynomial (Fin r) k) →ₗ[k] (Fin q → MvPolynomial (Fin r) k))
      (n : ℕ), IsDiffOp k (MvPolynomial (Fin r) k) n T ∧ ∀ m : M, T m.1 = L m := by
  classical
  let A := MvPolynomial (Fin r) k
  obtain ⟨G, hG⟩ := L.exists_extend
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
  let F (j : Fin q) (i : Fin p) : A →ₗ[k] A :=
    (LinearMap.proj j).comp (G.comp (LinearMap.single k (fun _ => A) i))
  have hD (j : Fin q) (i : Fin p) := scalar_density (F j i) (s.image fun m => m.1 i)
  choose d hd using hD
  let T : (Fin p → A) →ₗ[k] (Fin q → A) :=
    ∑ i : Fin p, ∑ j : Fin q, (LinearMap.single k (fun _ => A) j).comp
      ((d j i).val.comp (LinearMap.proj i))
  have hT : ∃ n, IsDiffOp k A n T := by
    apply sum_order
    intro i _
    apply sum_order
    intro j _
    obtain ⟨n, hn⟩ := (d j i).property
    have hi : IsDiffOp k A 0 (LinearMap.proj i : (Fin p → A) →ₗ[k] A) := by
      intro a f
      rfl
    have hj : IsDiffOp k A 0 (LinearMap.single k (fun _ : Fin q => A) j) := by
      intro a x
      exact Pi.single_smul' j a x
    exact ⟨n, by simpa only [Nat.zero_add, Nat.add_zero] using order_comp hj (order_comp hn hi)⟩
  obtain ⟨n, hn⟩ := hT
  have he : T.comp M.subtype = L := by
    apply agree_on_span s hs
    intro m hm
    funext j
    have hagree (i : Fin p) : (d j i).val (m.1 i) = F j i (m.1 i) :=
      hd j i _ (Finset.mem_image_of_mem (fun m : M => m.1 i) hm)
    change T m.1 j = L m j
    calc
      T m.1 j = ∑ i : Fin p, F j i (m.1 i) := by
        simp [T, LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply, hagree]
      _ = G (∑ i : Fin p, Pi.single i (m.1 i)) j := by
        simp only [F, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
          map_sum, Finset.sum_apply]
      _ = L m j := by
        rw [LinearMap.sum_single_apply]
        exact congrFun (LinearMap.congr_fun hG m) j
  exact ⟨T, n, hn, LinearMap.congr_fun he⟩

end DensityProof

theorem OMA.solution : type_of% @OMA.S_mo_255721.main := by
  refine ⟨DensityProof.affine, ?_, DensityProof.jacobson⟩
  intro k _ _
  exact EllProof.elliptic
