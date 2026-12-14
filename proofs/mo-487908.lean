import OMAStatements.S_mo_487908
import Mathlib

-- Problem: mo-487908
-- Upstream: https://mathoverflow.net/questions/487908
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_487908

open OMA.S_mo_487908

section General

variable {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
  {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)

theorem eq_from_ip (x y : S.H.Carrier) (h : ∀ z, S.H.ip z x = S.H.ip z y) : x = y :=
  S.omega_cyclic x y fun _ => h _

theorem separating (T R : LinOp K S.H) (ht : InCommutant S T) (hr : InCommutant S R)
    (h : T.toFun S.omega = R.toFun S.omega) : OpEq T R := by
  have hh : ∀ a, T.toFun ((S.pi a).toFun S.omega) = R.toFun ((S.pi a).toFun S.omega) := by
    intro a
    exact (ht a S.omega).trans ((congrArg (S.pi a).toFun h).trans (hr a S.omega).symm)
  have ha : ∀ y, T.adj y = R.adj y := by
    intro y
    apply S.omega_cyclic
    intro a
    rw [← T.adj_spec, ← R.adj_spec, hh]
  intro x
  apply eq_from_ip S
  intro z
  rw [S.H.ip_symm z (T.toFun x), S.H.ip_symm z (R.toFun x), T.adj_spec, R.adj_spec, ha]

theorem fixedE (T : LinOp K S.H) (ht : InFixedCommutant S T) :
    OpEq (compOp T S.E) (compOp S.E T) := by
  have fix : ∀ x, S.E.toFun (T.toFun (S.E.toFun x)) = T.toFun (S.E.toFun x) := by
    intro x
    apply (S.E_fixed_iff _).mpr
    intro g
    exact ((ht.2 g (S.E.toFun x)).symm.trans
      (congrArg T.toFun ((S.E_fixed_iff _).mp (S.E_idem x) g)))
  have ha : ∀ g x, T.adj ((S.U g).toFun x) = (S.U g).toFun (T.adj x) := by
    intro g x
    apply eq_from_ip S
    intro z
    have hi : grp.inv (grp.inv g) = g := by
      rw [← grp.one_mul (grp.inv (grp.inv g)), ← grp.mul_inv g, grp.mul_assoc,
        grp.mul_inv (grp.inv g), grp.mul_one]
    have hu (y : S.H.Carrier) : (S.U (grp.inv g)).adj y = (S.U g).toFun y := by
      rw [S.U_unitary, hi]
    rw [← T.adj_spec, ← hu x, ← (S.U (grp.inv g)).adj_spec]
    have h := ht.2 (grp.inv g) z
    change T.toFun ((S.U (grp.inv g)).toFun z) = (S.U (grp.inv g)).toFun (T.toFun z) at h
    rw [← h, T.adj_spec, (S.U (grp.inv g)).adj_spec, hu]
  have fixa : ∀ x, S.E.toFun (T.adj (S.E.toFun x)) = T.adj (S.E.toFun x) := by
    intro x
    apply (S.E_fixed_iff _).mpr
    intro g
    rw [← ha, (S.E_fixed_iff _).mp (S.E_idem x) g]
  intro x
  change T.toFun (S.E.toFun x) = S.E.toFun (T.toFun x)
  rw [← fix x]
  apply eq_from_ip S
  intro z
  rw [S.H.ip_symm z, S.H.ip_symm z, S.E.adj_spec, S.E.adj_spec, S.E_selfAdj,
    T.adj_spec, T.adj_spec, S.E.adj_spec, S.E_selfAdj, fixa]

def scalarOp (c : K.Carrier) : LinOp K S.H where
  toFun := S.H.smul c
  adj := S.H.smul (K.star c)
  map_add := S.H.smul_add c
  map_smul d x := by rw [← S.H.mul_smul, ← S.H.mul_smul, K.mul_comm c d]
  adj_add := S.H.smul_add _
  adj_smul d x := by rw [← S.H.mul_smul, ← S.H.mul_smul, K.mul_comm (K.star c) d]
  adj_spec x y := by
    rw [S.H.ip_symm (S.H.smul c x), S.H.ip_smul_right, K.star_mul,
      ← S.H.ip_symm, S.H.ip_smul_right]

theorem erg_central (he : IsGErgodic S) : IsGCentral S := by
  intro T ht
  obtain ⟨c, hc⟩ := he (T.toFun S.omega) (fun g =>
    (ht.2 g S.omega).symm.trans (congrArg T.toFun (S.U_omega g)))
  have h := separating S T (scalarOp S c) ht.1
    (fun a x => ((S.pi a).map_smul c x).symm) hc
  intro R _ x
  change T.toFun (R.toFun x) = R.toFun (T.toFun x)
  rw [h (R.toFun x), h x]
  exact (R.map_smul c x).symm

theorem central_ab (hc : IsGCentral S) : FixedCommutantAbelian S :=
  fun T R ht hr => hc T ht R hr.1

theorem eomega : S.E.toFun S.omega = S.omega :=
  (S.E_fixed_iff _).mpr S.U_omega

def C (a : A.Carrier) (x : S.H.Carrier) : S.H.Carrier :=
  S.E.toFun ((S.pi a).toFun x)

theorem c_comm_T (T : LinOp K S.H) (h : InFixedCommutant S T) (a : A.Carrier) (x : S.H.Carrier) :
    C S a (T.toFun x) = T.toFun (C S a x) := by
  unfold C
  have h1 := h.1 a x
  have h2 := fixedE S T h ((S.pi a).toFun x)
  exact (congrArg S.E.toFun h1.symm).trans h2.symm

theorem ab_cyclic (hcy : HasFixedCyclic S) (hab : IsGAbelian S) :
    FixedCommutantAbelian S := by
  intro T R ht hr
  have fx (Q : LinOp K S.H) (hq : InFixedCommutant S Q) : S.E.toFun (Q.toFun S.omega) = Q.toFun S.omega :=
    (S.E_fixed_iff _).mpr fun g => (hq.2 g S.omega).symm.trans (congrArg Q.toFun (S.U_omega g))
  obtain ⟨a, ha⟩ := hcy _ (fx T ht)
  obtain ⟨b, hb⟩ := hcy _ (fx R hr)
  apply separating S (compOp T R) (compOp R T)
  · intro d x
    exact (congrArg T.toFun (hr.1 d x)).trans (ht.1 d (R.toFun x))
  · intro d x
    exact (congrArg R.toFun (ht.1 d x)).trans (hr.1 d (T.toFun x))
  · change T.toFun (R.toFun S.omega) = R.toFun (T.toFun S.omega)
    change C S a S.omega = T.toFun S.omega at ha
    change C S b S.omega = R.toFun S.omega at hb
    rw [← hb, ← c_comm_T S T ht, ← ha, ← c_comm_T S R hr, ← hb]
    have h := hab b a S.omega
    change C S b (C S a (S.E.toFun S.omega)) = C S a (C S b (S.E.toFun S.omega)) at h
    rwa [eomega] at h

theorem dual_ab (hcy : HasFixedCommutantCyclic S) (hab : FixedCommutantAbelian S) :
    IsGAbelian S := by
  intro a b x
  change C S a (C S b (S.E.toFun x)) = C S b (C S a (S.E.toFun x))
  have hω (a b : A.Carrier) : C S a (C S b S.omega) = C S b (C S a S.omega) := by
    obtain ⟨T, ht, hT⟩ := hcy a
    obtain ⟨R, hr, hR⟩ := hcy b
    change T.toFun S.omega = C S a S.omega at hT
    change R.toFun S.omega = C S b S.omega at hR
    calc
      _ = R.toFun (T.toFun S.omega) := by rw [← hR, c_comm_T S R hr, hT]
      _ = T.toFun (R.toFun S.omega) := hab R T hr ht S.omega
      _ = _ := by rw [hR, ← c_comm_T S T ht, hT]
  have hip (d : A.Carrier) (y z : S.H.Carrier)
      (hy : S.E.toFun y = y) (hz : S.E.toFun z = z) :
      S.H.ip y (C S d z) = S.H.ip (C S (A.star d) y) z := by
    unfold C
    rw [← S.E_selfAdj, ← S.E.adj_spec, hy]
    have hh : (S.pi (A.star d)).adj z = (S.pi d).toFun z := by rw [← S.pi_star, A.star_star]
    rw [← hh, ← (S.pi (A.star d)).adj_spec]
    rw [S.E.adj_spec, S.E_selfAdj, hz]
  apply S.omega_cyclic
  intro d
  obtain ⟨T, ht, hT⟩ := hcy d
  have hd (y : S.H.Carrier) (hy : S.E.toFun y = y) :
      S.H.ip ((S.pi d).toFun S.omega) y = S.H.ip (T.toFun S.omega) y := by
    rw [hT, S.E.adj_spec, S.E_selfAdj, hy]
  have hf (a : A.Carrier) (y : S.H.Carrier) : S.E.toFun (C S a y) = C S a y :=
    S.E_idem _
  have htω : S.E.toFun (T.toFun S.omega) = T.toFun S.omega := by
    rw [hT]
    exact S.E_idem _
  rw [hd _ (hf _ _), hd _ (hf _ _)]
  rw [hip a _ _ htω (hf _ _), hip b _ _ htω (hf _ _)]
  rw [hip b _ _ (hf _ _) (S.E_idem x), hip a _ _ (hf _ _) (S.E_idem x)]
  rw [c_comm_T S T ht, c_comm_T S T ht, c_comm_T S T ht, c_comm_T S T ht, hω]

end General
end OMA.Aux_mo_487908

namespace OMA.Aux_mo_487908

open OMA.S_mo_487908

abbrev QK : StarCommRing where
  Carrier := ℚ
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  star := id
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_neg := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  mul_comm := mul_comm
  left_distrib := mul_add
  right_distrib := add_mul
  star_add := fun _ _ => rfl
  star_mul := fun _ _ => rfl
  star_one := rfl
  star_star := fun _ => rfl

section Model

variable (B : Type) [Ring B] [Algebra ℚ B] [StarRing B]

abbrev BA : StarAlg QK where
  Carrier := B
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  smul := (· • ·)
  star := star
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_neg := add_neg_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℚ
  smul_mul_assoc := smul_mul_assoc
  mul_smul_comm := mul_smul_comm
  star_add := star_add
  star_mul := star_mul
  star_smul := star_rat_smul
  star_one := star_one B
  star_star := star_star

structure Model where
  phi : B →ₗ[ℚ] ℚ
  phi_one : phi 1 = 1
  phi_star : ∀ x, phi (star x) = phi x
  phi_trace : ∀ x y, phi (x * y) = phi (y * x)
  phi_def : ∀ x, phi (star x * x) = 0 → x = 0
  f : B →ₐ[ℚ] B
  f_inv : ∀ x, f (f x) = x
  f_star : ∀ x, f (star x) = star (f x)
  f_phi : ∀ x, phi (f x) = phi x

variable {B} (M : Model B)

def ip (x y : B) : ℚ := M.phi (star x * y)

theorem ip_sym (x y : B) : ip M x y = ip M y x := by
  unfold ip
  rw [← M.phi_star (star y * x), star_mul, star_star]

theorem ip_add (x y z : B) : ip M x (y + z) = ip M x y + ip M x z := by
  simp [ip, mul_add]

theorem ip_smul (x : B) (c : ℚ) (y : B) : ip M x (c • y) = c * ip M x y := by
  simp [ip, smul_eq_mul]

abbrev BH : InnerSpace QK where
  Carrier := B
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  ip := ip M
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  add_neg := add_neg_cancel
  add_comm := add_comm
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul ℚ
  ip_add_right := ip_add M
  ip_smul_right := ip_smul M
  ip_symm := ip_sym M
  ip_pos_def := M.phi_def

def leftOp (a : B) : LinOp QK (BH M) where
  toFun := fun x => a * x
  adj := fun x => star a * x
  map_add := mul_add a
  map_smul := fun c x => mul_smul_comm c a x
  adj_add := mul_add (star a)
  adj_smul := fun c x => mul_smul_comm c (star a) x
  adj_spec := by
    intro x y
    change ip M (a * x) y = ip M x (star a * y)
    simp only [ip, star_mul, mul_assoc]

def rightOp (a : B) : LinOp QK (BH M) where
  toFun := fun x => x * a
  adj := fun x => x * star a
  map_add := fun x y => add_mul x y a
  map_smul := fun c x => smul_mul_assoc c x a
  adj_add := fun x y => add_mul x y (star a)
  adj_smul := fun c x => smul_mul_assoc c x (star a)
  adj_spec := by
    intro x y
    change ip M (x * a) y = ip M x (y * star a)
    simp only [ip, star_mul, mul_assoc]
    rw [M.phi_trace (star a), mul_assoc]

abbrev BG : GroupData Bool where
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

def switch (g : Bool) : B →ₐ[ℚ] B := if g then M.f else AlgHom.id ℚ B

theorem switch_inv (g : Bool) (x : B) : switch M g (switch M g x) = x := by
  cases g <;> simp [switch, M.f_inv]

theorem switch_star (g : Bool) (x : B) : switch M g (star x) = star (switch M g x) := by
  cases g <;> simp [switch, M.f_star]

theorem switch_mul (g h : Bool) (x : B) :
    switch M (Bool.xor g h) x = switch M g (switch M h x) := by
  cases g <;> cases h <;> simp [switch, M.f_inv]

abbrev BT : GroupAction (BA B) Bool BG where
  act g :=
    { toFun := switch M g
      invFun := switch M g
      left_inv := switch_inv M g
      right_inv := switch_inv M g
      map_add := map_add (switch M g)
      map_mul := map_mul (switch M g)
      map_one := map_one (switch M g)
      map_smul := map_smul (switch M g).toLinearMap
      map_star := switch_star M g }
  act_one := fun _ => rfl
  act_mul := switch_mul M

theorem f_ip (x y : B) : ip M (M.f x) y = ip M x (M.f y) := by
  unfold ip
  rw [← M.f_star, ← M.f_inv y, ← map_mul, M.f_phi, M.f_inv]

def uOp (g : Bool) : LinOp QK (BH M) where
  toFun := switch M g
  adj := switch M g
  map_add := map_add (switch M g)
  map_smul := map_smul (switch M g).toLinearMap
  adj_add := map_add (switch M g)
  adj_smul := map_smul (switch M g).toLinearMap
  adj_spec := by
    intro x y
    change ip M (switch M g x) y = ip M x (switch M g y)
    cases g <;> simp [switch, f_ip]

def avg (x : B) : B := (1/2 : ℚ) • (x + M.f x)

theorem avg_fixed (x : B) : M.f (avg M x) = avg M x := by
  simp [avg, M.f_inv, add_comm]

theorem avg_of_fixed (x : B) (hx : M.f x = x) : avg M x = x := by
  rw [avg, hx, ← two_smul ℚ x, ← mul_smul]
  norm_num

theorem avg_iff (x : B) : avg M x = x ↔ M.f x = x := by
  constructor
  · intro h
    rw [← h]
    exact avg_fixed M x
  · exact avg_of_fixed M x

def eOp : LinOp QK (BH M) where
  toFun := avg M
  adj := avg M
  map_add := by
    intro x y
    change avg M (x + y) = avg M x + avg M y
    simp only [avg, map_add, smul_add]
    abel
  map_smul := by
    intro c x
    change avg M (c • x) = c • avg M x
    simp only [avg, map_smul, ← smul_add, smul_comm (1/2 : ℚ) c]
  adj_add := by
    intro x y
    change avg M (x + y) = avg M x + avg M y
    simp only [avg, map_add, smul_add]
    abel
  adj_smul := by
    intro c x
    change avg M (c • x) = c • avg M x
    simp only [avg, map_smul, ← smul_add, smul_comm (1/2 : ℚ) c]
  adj_spec := by
    intro x y
    change ip M (avg M x) y = ip M x (avg M y)
    rw [ip_sym M (avg M x)]
    simp only [avg, ip_smul, ip_add, ip_sym M y x, f_ip M, ip_sym M y (M.f x)]

abbrev BS : CovariantGNS QK (BA B) Bool BG (BT M) where
  H := BH M
  pi := leftOp M
  pi_add := add_mul
  pi_mul := mul_assoc
  pi_one := one_mul
  pi_smul := smul_mul_assoc
  pi_star := fun _ _ => rfl
  omega := 1
  omega_unit := by
    change M.phi (star (1 : B) * 1) = 1
    simpa only [star_one, mul_one] using M.phi_one
  omega_cyclic := by
    intro x y h
    change ∀ a : B, ip M (a * 1) x = ip M (a * 1) y at h
    simp only [mul_one] at h
    apply sub_eq_zero.mp
    apply M.phi_def
    have hh := h (x - y)
    unfold ip at hh
    rw [mul_sub, map_sub, hh, sub_self]
  U := uOp M
  U_one := fun _ => rfl
  U_mul := switch_mul M
  U_unitary := fun _ _ => rfl
  U_omega := fun g => map_one (switch M g)
  covariant := fun g => map_mul (switch M g)
  E := eOp M
  E_idem := fun x => avg_of_fixed M _ (avg_fixed M x)
  E_selfAdj := fun _ => rfl
  E_fixed_iff := by
    intro x
    change avg M x = x ↔ ∀ g : Bool, switch M g x = x
    rw [avg_iff]
    constructor
    · intro h g
      cases g <;> simp [switch, h]
    · intro h
      exact h true

end Model

end OMA.Aux_mo_487908

namespace OMA.Aux_mo_487908
open OMA.S_mo_487908

section ModelProperties

variable {B : Type} [Ring B] [Algebra ℚ B] [StarRing B] (M : Model B)

theorem avg_mul_fixed (a x : B) (hx : M.f x = x) : avg M (a * x) = avg M a * x := by
  simp only [avg, map_mul, hx, add_mul, smul_mul_assoc]

theorem commutant_value (T : LinOp QK (BH M)) (hT : InCommutant (BS M) T) (x : B) :
    T.toFun x = x * T.toFun 1 := by
  have h := hT x 1
  change T.toFun (x * 1) = x * T.toFun 1 at h
  rwa [mul_one] at h

theorem right_commutant (a : B) : InCommutant (BS M) (rightOp M a) := by
  intro b x
  change (b * x) * a = b * (x * a)
  exact mul_assoc _ _ _

theorem fixed_value (T : LinOp QK (BH M)) (hT : InFixedCommutant (BS M) T) :
    M.f (T.toFun 1) = T.toFun 1 := by
  have h := hT.2 true 1
  change T.toFun (M.f 1) = M.f (T.toFun 1) at h
  rw [map_one] at h
  exact h.symm

theorem right_fixed (a : B) (ha : M.f a = a) : InFixedCommutant (BS M) (rightOp M a) := by
  refine ⟨right_commutant M a, ?_⟩
  intro g x
  change switch M g x * a = switch M g (x * a)
  cases g <;> simp [switch, ha]

theorem model_cyclic : HasFixedCyclic (BS M) := by
  intro x h
  change avg M x = x at h
  refine ⟨x, ?_⟩
  change avg M (x * 1) = x
  rwa [mul_one]

theorem model_central (h : ∀ a : B, M.f a = a → ∀ b : B, a * b = b * a) :
    IsGCentral (BS M) := by
  intro T ht R hr x
  change T.toFun (R.toFun x) = R.toFun (T.toFun x)
  calc
    _ = (x * R.toFun 1) * T.toFun 1 := by
      rw [commutant_value M T ht.1 (R.toFun x), commutant_value M R hr x]
    _ = (x * T.toFun 1) * R.toFun 1 := by
      rw [mul_assoc, mul_assoc, h _ (fixed_value M T ht) (R.toFun 1)]
    _ = _ := by rw [commutant_value M R hr (T.toFun x), commutant_value M T ht.1 x]

theorem model_not_central (a b : B) (ha : M.f a = a) (hn : a * b ≠ b * a) :
    ¬ IsGCentral (BS M) := by
  intro h
  have hh := h (rightOp M a) (right_fixed M a ha) (rightOp M b) (right_commutant M b) 1
  change (1 * b) * a = (1 * a) * b at hh
  rw [one_mul, one_mul] at hh
  exact hn hh.symm

theorem model_ab (h : ∀ a b : B, M.f a = a → M.f b = b → a * b = b * a) :
    IsGAbelian (BS M) := by
  intro a b x
  change avg M (a * avg M (b * avg M x)) = avg M (b * avg M (a * avg M x))
  rw [avg_mul_fixed M a _ (avg_fixed M _), avg_mul_fixed M b _ (avg_fixed M _),
    avg_mul_fixed M b _ (avg_fixed M _), avg_mul_fixed M a _ (avg_fixed M _),
    ← mul_assoc, ← mul_assoc, h _ _ (avg_fixed M a) (avg_fixed M b)]

theorem model_not_ab (a b : B) (ha : M.f a = a) (hb : M.f b = b) (hn : a * b ≠ b * a) :
    ¬ IsGAbelian (BS M) := by
  intro h
  have hh := h a b 1
  change avg M (a * avg M (b * avg M 1)) = avg M (b * avg M (a * avg M 1)) at hh
  rw [avg_mul_fixed M a _ (avg_fixed M _), avg_mul_fixed M b _ (avg_fixed M _),
    avg_mul_fixed M b _ (avg_fixed M _), avg_mul_fixed M a _ (avg_fixed M _),
    avg_of_fixed M 1 (map_one M.f), mul_one, mul_one, avg_of_fixed M a ha, avg_of_fixed M b hb] at hh
  exact hn hh

theorem model_not_fixedAb (a b : B) (ha : M.f a = a) (hb : M.f b = b) (hn : a * b ≠ b * a) :
    ¬ FixedCommutantAbelian (BS M) := by
  intro h
  have hh := h (rightOp M b) (rightOp M a) (right_fixed M b hb) (right_fixed M a ha) 1
  change (1 * a) * b = (1 * b) * a at hh
  rw [one_mul, one_mul] at hh
  exact hn hh

theorem model_erg (h : ∀ a : B, M.f a = a → ∃ c : ℚ, a = c • (1 : B)) :
    IsGErgodic (BS M) := by
  intro x hx
  exact h x (hx true)

theorem model_not_erg (a : B) (ha : M.f a = a) (hn : ∀ c : ℚ, a ≠ c • (1 : B)) :
    ¬ IsGErgodic (BS M) := by
  intro h
  obtain ⟨c, hc⟩ := h a (fun g => by
    change switch M g a = a
    cases g <;> simp [switch, ha])
  exact hn c hc

end ModelProperties
end OMA.Aux_mo_487908

namespace OMA.Aux_mo_487908
open OMA.S_mo_487908

section Matrices

abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

def D : Mat := Matrix.diagonal ![1, -1]

def N : Mat := !![0, 1; 0, 0]

theorem DD : D * D = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]

theorem Dstar : star D = D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.star_apply, Matrix.diagonal_apply]

def matF : Mat →ₐ[ℚ] Mat where
  toFun x := D * x * D
  map_one' := by rw [mul_one, DD]
  map_mul' x y := by
    change D * (x * y) * D = (D * x * D) * (D * y * D)
    calc
      _ = D * x * (D * D) * y * D := by rw [DD, mul_one, mul_assoc D x y]
      _ = _ := by noncomm_ring
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by
    change D * algebraMap ℚ Mat c * D = algebraMap ℚ Mat c
    rw [← Algebra.commutes c D, mul_assoc, DD, mul_one]

theorem matF_inv (x : Mat) : matF (matF x) = x := by
  change D * (D * x * D) * D = x
  calc
    _ = (D * D) * x * (D * D) := by noncomm_ring
    _ = _ := by rw [DD, one_mul, mul_one]

theorem matF_star (x : Mat) : matF (star x) = star (matF x) := by
  change D * star x * D = star (D * x * D)
  rw [star_mul, star_mul, Dstar]
  exact mul_assoc _ _ _

def matPhi : Mat →ₗ[ℚ] ℚ := (1/2 : ℚ) • Matrix.traceLinearMap (Fin 2) ℚ ℚ

theorem matPhi_apply (x : Mat) : matPhi x = (1/2 : ℚ) * Matrix.trace x := rfl

def matModel (b : Bool) : Model Mat where
  phi := matPhi
  phi_one := by norm_num [matPhi_apply, Matrix.trace_one]
  phi_star x := by
    rw [matPhi_apply, matPhi_apply]
    change (1/2 : ℚ) * x.conjTranspose.trace = (1/2 : ℚ) * x.trace
    rw [Matrix.trace_conjTranspose, star_trivial]
  phi_trace x y := by
    rw [matPhi_apply, matPhi_apply, Matrix.trace_mul_comm]
  phi_def x hx := by
    rw [matPhi_apply, mul_eq_zero] at hx
    rcases hx with h | h
    · norm_num at h
    · exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h
  f := if b then matF else AlgHom.id ℚ Mat
  f_inv := by
    cases b <;> simp [matF_inv]
  f_star := by
    cases b <;> simp [matF_star]
  f_phi := by
    intro x
    cases b
    · rfl
    · change matPhi (D * x * D) = matPhi x
      rw [matPhi_apply, matPhi_apply, Matrix.trace_mul_comm (D * x) D,
        ← mul_assoc, DD, one_mul]

theorem D_fixed (b : Bool) : (matModel b).f D = D := by
  cases b
  · rfl
  · change D * D * D = D
    rw [DD, one_mul]

theorem N_fixed : (matModel false).f N = N := rfl

theorem D_N_noncomm : D * N ≠ N * D := by
  intro h
  have hh := congrArg (fun x : Mat => x 0 1) h
  norm_num [D, N, Matrix.diagonal_mul, Matrix.mul_diagonal] at hh

theorem D_not_scalar (c : ℚ) : D ≠ c • (1 : Mat) := by
  intro h
  have h0 := congrArg (fun x : Mat => x 0 0) h
  have h1 := congrArg (fun x : Mat => x 1 1) h
  norm_num [D, Matrix.diagonal_apply, Matrix.one_apply] at h0 h1
  linarith

theorem fixed_offdiag (x : Mat) (h : (matModel true).f x = x) :
    x 0 1 = 0 ∧ x 1 0 = 0 := by
  change D * x * D = x at h
  have h0 := congrArg (fun x : Mat => x 0 1) h
  have h1 := congrArg (fun x : Mat => x 1 0) h
  norm_num [D, Matrix.diagonal_mul, Matrix.mul_diagonal] at h0 h1
  constructor <;> linarith

theorem mat_fixed_comm (x y : Mat) (hx : (matModel true).f x = x)
    (hy : (matModel true).f y = y) : x * y = y * x := by
  obtain ⟨hx0, hx1⟩ := fixed_offdiag x hx
  obtain ⟨hy0, hy1⟩ := fixed_offdiag y hy
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1, hy0, hy1, mul_comm]

end Matrices

section Pair

abbrev Pair := ℚ × ℚ

def pairPhi : Pair →ₗ[ℚ] ℚ where
  toFun x := (x.1 + x.2) / 2
  map_add' x y := by
    change (x.1 + y.1 + (x.2 + y.2)) / 2 = (x.1 + x.2) / 2 + (y.1 + y.2) / 2
    ring
  map_smul' c x := by
    change (c * x.1 + c * x.2) / 2 = c * ((x.1 + x.2) / 2)
    ring

def pairModel : Model Pair where
  phi := pairPhi
  phi_one := by change ((1 : ℚ) + 1) / 2 = 1; norm_num
  phi_star x := by rfl
  phi_trace x y := by rw [mul_comm]
  phi_def x h := by
    change (x.1 * x.1 + x.2 * x.2) / 2 = 0 at h
    have h0 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h1 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact Prod.ext h0 h1
  f := AlgHom.id ℚ Pair
  f_inv := fun _ => rfl
  f_star := fun _ => rfl
  f_phi := fun _ => rfl

def pairWitness : Pair := (1, 0)

theorem pair_not_scalar (c : ℚ) : pairWitness ≠ c • (1 : Pair) := by
  intro h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  change (1 : ℚ) = c * 1 at h0
  change (0 : ℚ) = c * 1 at h1
  linarith

def ratModel : Model ℚ where
  phi := LinearMap.id
  phi_one := rfl
  phi_star := fun _ => rfl
  phi_trace x y := by rw [mul_comm]
  phi_def x h := by
    change x * x = 0 at h
    exact (mul_eq_zero.mp h).elim id id
  f := AlgHom.id ℚ ℚ
  f_inv := fun _ => rfl
  f_star := fun _ => rfl
  f_phi := fun _ => rfl

end Pair

end OMA.Aux_mo_487908

open OMA.S_mo_487908 OMA.Aux_mo_487908 in
theorem OMA.solution : type_of% @OMA.S_mo_487908.main := by
  constructor
  · intro K A G grp tau S
    exact ⟨separating S, fixedE S, erg_central S, central_ab S, ab_cyclic S, dual_ab S⟩
  · refine ⟨QK, ?_, ?_, ?_, ?_⟩
    · let M := matModel false
      exact ⟨BA Mat, Bool, BG, BT M, BS M, model_cyclic M,
        model_not_ab M D N (D_fixed false) N_fixed D_N_noncomm,
        model_not_fixedAb M D N (D_fixed false) N_fixed D_N_noncomm,
        model_not_central M D N (D_fixed false) D_N_noncomm,
        model_not_erg M D (D_fixed false) D_not_scalar⟩
    · let M := matModel true
      have ha := model_ab M mat_fixed_comm
      exact ⟨BA Mat, Bool, BG, BT M, BS M, model_cyclic M, ha,
        ab_cyclic (BS M) (model_cyclic M) ha,
        model_not_central M D N (D_fixed true) D_N_noncomm,
        model_not_erg M D (D_fixed true) D_not_scalar⟩
    · have hc := model_central pairModel (fun a _ b => mul_comm a b)
      have ha := model_ab pairModel (fun a b _ _ => mul_comm a b)
      exact ⟨BA Pair, Bool, BG, BT pairModel, BS pairModel, model_cyclic pairModel, hc, ha,
        central_ab (BS pairModel) hc,
        model_not_erg pairModel pairWitness rfl pair_not_scalar⟩
    · have he : IsGErgodic (BS ratModel) := model_erg ratModel
        (fun a _ => ⟨a, by simp⟩)
      have hc := erg_central (BS ratModel) he
      have ha := model_ab ratModel (fun a b _ _ => mul_comm a b)
      exact ⟨BA ℚ, Bool, BG, BT ratModel, BS ratModel, model_cyclic ratModel,
        he, hc, ha, central_ab (BS ratModel) hc⟩
